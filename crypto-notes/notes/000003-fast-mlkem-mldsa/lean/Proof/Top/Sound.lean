import Proof.Top.SoundOps
import Proof.Top.SoundCall
import Proof.Top.SoundSim
import Proof.Top.SoundEnds
/-! # Soundness of symbolic execution -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {Z : Scene}

theorem Vals.more {Γ σ a x l y} (h : V.Is Γ σ a x) (k : Vals Γ σ l y) : Vals Γ σ (a :: l) (x :: y) :=
  ⟨by simp [k.1], fun e he => by rcases List.mem_cons.1 he with rfl | he; exact h; exact k.2 e he⟩

theorem Vals.nil {Γ σ} : Vals Γ σ [] [] := ⟨rfl, fun _ h => nomatch h⟩

/-- A step, followed by another if the first gives a value. -/
theorem then_on {γ : Type} {Pre : List Bytes → γ → Prop} {c s t} {run : K → Tree} {J : Step Z End γ} {f : V → S → K → Tree}
    (grows : Grows Pre) (h : Does Z c s run)
    (jump : ∀ [Z.At] g v m j v' m' l, Ev Z.P Z.X Z.Λ (.code c) v m (.error j) v' m' l → J g v m (.error j) v' m' l) (top : s.top = t)
    (next : ∀ a s', s'.top = t → SimT Z (fun σ (g : γ × Val) => Pre σ g.1 ∧ a.Is Z.Γ σ g.2) (f a s') s' t (Out.Is Z.Γ)
      fun g v1 m1 e v2 m2 l2 => ∀ v m l1, Ev Z.P Z.X Z.Λ (.code c) v m (.ok [g.2]) v1 m1 l1 → J g.1 v m e v2 m2 (l2 ++ l1)) :
    SimT Z Pre (fun k => run (on k fun a s => f a s k)) s t (Out.Is Z.Γ) J := by
  refine SimT.bind (run2 := fun o s k => on k (fun a s => f a s k) o s) (J1 := fun _ => Ev Z.P Z.X Z.Λ (.code c)) grows
    ((h.at top).imp fun _ _ _ => ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, j⟩⟩) fun o s' top' => ?_
  cases o with
  | ok a =>
    exact (next a s' top').imp fun σ g ⟨p, x, e, i⟩ => ⟨(g.1, x), ⟨p, i⟩, fun _ _ y _ _ _ _ _ i j =>
      ⟨y, i, fun v m l1 j1 => j v m l1 (e ▸ j1)⟩⟩
  | brk => exact .pure [] top' fun _ _ v m g ⟨_, e⟩ rel => ⟨g.2, v, m, fun _ _ _ j => by
      rw [show g.2 = _ from e] at j ⊢; exact jump _ _ _ _ _ _ _ j, e, rel⟩
  | cont => exact .pure [] top' fun _ _ v m g ⟨_, e⟩ rel => ⟨g.2, v, m, fun _ _ _ j => by
      rw [show g.2 = _ from e] at j ⊢; exact jump _ _ _ _ _ _ _ j, e, rel⟩
  | ret a => exact .pure [] top' fun _ _ v m g ⟨_, x, e, i⟩ rel => ⟨g.2, v, m, fun _ _ _ j => by
      rw [e] at j ⊢; exact jump _ _ _ _ _ _ _ j, ⟨x, e, i⟩, rel⟩

def chain : List (S → K → Tree) → S → K → (List V → S → Tree) → Tree
  | [], s, _, f => f [] s
  | r :: l, s, k, f => r s (on k fun a s => chain l s k fun x s => f (a :: x) s)

/-- The operands, and then `f`. -/
theorem chain_sound {γ : Type} {t} : ∀ (l : List (Code × (S → K → Tree))) (_ : ∀ e ∈ l, ∀ s, Does Z e.1 s (e.2 s)) (s : S) (_ : s.top = t)
    {Pre : List Bytes → γ → Prop} (_ : Grows Pre) {J : Step Z End γ} {f : List V → S → K → Tree}
    (_ : ∀ [Z.At] g v m j v' m' e, Ev Z.P Z.X Z.Λ (.list (l.map (·.1))) v m (.error j) v' m' e → J g v m (.error j) v' m' e)
    (_ : ∀ a s', s'.top = t → SimT Z (fun σ (g : γ × List Val) => Pre σ g.1 ∧ Vals Z.Γ σ a g.2) (f a s') s' t (Out.Is Z.Γ)
      fun g v1 m1 e v2 m2 l2 => ∀ v m l1, Ev Z.P Z.X Z.Λ (.list (l.map (·.1))) v m (.ok g.2) v1 m1 l1 → J g.1 v m e v2 m2 (l2 ++ l1)),
    SimT Z Pre (fun k => chain (l.map (·.2)) s k fun a s => f a s k) s t (Out.Is Z.Γ) J
  | [], _, s, top, _, _, _, _, _, next =>
    (next [] s top).imp fun _ g p => ⟨(g, []), ⟨p, .nil⟩, fun _ _ x _ _ _ _ _ i j => ⟨x, i, by simpa using j _ _ _ .nil⟩⟩
  | e :: l, h, s, top, Pre, grows, J, f, jump, next => by
    refine then_on (f := fun a s k => chain (l.map (·.2)) s k fun x s => f (a :: x) s k) grows (h e (by simp) s)
      (fun g v m j v' m' e j1 => jump _ _ _ _ _ _ _ (.consJump j1)) top fun a s' top' => ?_
    refine chain_sound l (fun e he => h e (by simp [he])) s' top' (fun _ _ _ p => ⟨grows _ _ _ p.1, p.2.mono⟩)
      (fun g v1 m1 j v2 m2 e2 j2 v m l1 j1 => jump _ _ _ _ _ _ _ (.cons j1 j2)) fun x s2 top2 => ?_
    exact (next (a :: x) s2 top2).imp fun σ g p => ⟨(g.1.1, g.1.2 :: g.2), ⟨p.1.1, .more p.1.2 p.2⟩, fun _ _ y _ _ _ _ _ i j =>
      ⟨y, i, fun v1 m1 l1 j2 v m l0 j1 => by rw [List.append_assoc]; exact j _ _ _ (.cons j1 j2)⟩⟩

theorem op_sound {c s} (l : List (Code × (S → K → Tree))) (ho : operands c = some (l.map (·.1))) (h : ∀ e ∈ l, ∀ s, Does Z e.1 s (e.2 s))
    (f : List V → S → (V → S → Tree) → Tree) (hf : ∀ a s, Acts Z c a s (f a s)) :
    Does Z c s fun k => chain (l.map (·.2)) s k fun a s => f a s fun v s => k (.ok v) s := by
  refine chain_sound l h s rfl (fun _ _ _ h => h) (f := fun a s k => f a s fun v s => k (.ok v) s)
    (fun _ _ _ _ _ _ _ j => .opJump ho j) fun a s' top => ?_
  have : SimT Z (Vals Z.Γ · a) (f a s') s' s.top _ _ := SimT.at (hf a s') top
  refine SimT.imp (SimT.bind (run2 := fun v s k => k (Out.ok v) s) (Is := Out.Is Z.Γ) (J := fun x v1 m1 e v2 m2 l2 =>
    ∀ v m l1, Ev Z.P Z.X Z.Λ (.list (l.map (·.1))) v m (.ok x) v1 m1 l1 → Ev Z.P Z.X Z.Λ (.code c) v m e v2 m2 (l2 ++ l1))
    (fun _ _ _ h => h.mono) this fun r s2 top2 => ?_) fun σ g p => ⟨g.2, p.2, fun _ _ y _ _ _ _ _ i j => ⟨y, i, j⟩⟩
  exact .pure [] top2 fun _ _ v m g p rel => ⟨.ok [g.2], v, m, fun _ _ _ j _ _ _ j1 => .op ho j1 j, ⟨_, rfl, p.2⟩, rel⟩

theorem truth_sound {γ : Type} {Pre : List Bytes → γ × Val → Prop} {c s t} {yes no : S → K → Tree} {J : Step Z End (γ × Val)}
    (is : ∀ σ g, Pre σ g → c.Is Z.Γ σ g.2)
    (hy : ∀ s', s'.top = s.top → SimT Z (fun σ g => Pre σ g ∧ g.2.truth = some true) (yes s') s' t (Out.Is Z.Γ) J)
    (hn : ∀ s', s'.top = s.top → SimT Z (fun σ g => Pre σ g ∧ g.2.truth = some false) (no s') s' t (Out.Is Z.Γ) J) :
    SimT Z Pre (fun k => truth c s (yes · k) (no · k)) s t (Out.Is Z.Γ) J := by
  have same {P' : List Bytes → γ × Val → Prop} {Q run s'} (h : SimT Z Q run s' t (Out.Is Z.Γ) J) (k : ∀ σ g, P' σ g → Q σ g) :
      SimT Z P' run s' t (Out.Is Z.Γ) J := h.imp fun σ g p => ⟨g, k σ g p, fun _ _ y _ _ _ _ _ i j => ⟨y, i, j⟩⟩
  cases c with
  | k n =>
    simp only [truth]
    cases e : Nat.beq n 0
    · exact same (hy s rfl) fun σ g p => ⟨p, by rw [show g.2 = _ from is σ g p]; simpa [Val.truth] using Nat.ne_of_beq_eq_false e⟩
    · exact same (hn s rfl) fun σ g p => ⟨p, by rw [show g.2 = _ from is σ g p]; simpa [Val.truth] using Nat.eq_of_beq_eq_true e⟩
  | ptr p => exact same (hy s rfl) fun σ g p => ⟨p, by rw [(is σ g p).1]; rfl⟩
  | far a => exact same (hy s rfl) fun σ g p => ⟨p, by rw [(is σ g p).1]; rfl⟩
  | fn f => exact same (hy s rfl) fun σ g p => ⟨p, by rw [show g.2 = _ from is σ g p]; rfl⟩
  | sym l =>
    exact .test (same (hy (tick s 2) rfl).tick fun σ g p => ⟨p.1, by rw [(is σ g p.1).1]; simpa [Val.truth] using p.2⟩)
      (same (hn (tick s 3) rfl).tick fun σ g p => ⟨p.1, by rw [(is σ g p.1).1]; simpa [Val.truth] using p.2⟩)
  | _ => exact .stuck

def CallsOk (Z : Scene) (call : Calls) : Prop := ∀ f args s, SimT Z (Vals Z.Γ · args) (call f args s) s s.top (Out.Is Z.Γ)
  fun x => Ev Z.P Z.X Z.Λ (.call f x)

theorem Out.Is.outlive {E P Γ m0 σ o e b} (ok : Ctx.Ok Γ E P m0) (h : Out.Is Γ σ o e) (hb : E.nArg ≤ b) :
    (o.outlive E b).Is Γ σ (e.outlive (Γ.size + (b - E.nArg))) := by
  cases o with
  | ok a => obtain ⟨x, rfl, i⟩ := h; exact ⟨_, rfl, i.outlive ok hb⟩
  | ret a => obtain ⟨x, rfl, i⟩ := h; exact ⟨_, rfl, i.outlive ok hb⟩
  | brk => cases h; rfl
  | cont => cases h; rfl

theorem scope_sound {x n al c s} {body : S → K → Tree} (h : ∀ s, Does Z c s (body s)) (z : 0 < al) :
    SimT Z (fun _ (_ : Unit) => True) (fun k => orStuck 24 (setVar s x (.ptr ⟨.loc (s.top - Z.E.nArg), 0, n, 0, false, none⟩)) fun s' =>
        body { s' with objs := s.objs.set s.top ⟨al, true, n, [.junk n]⟩, top := s.top + 1 } fun o t =>
          k (o.outlive Z.E s.top) { t with vars := t.vars.map (·.outlive Z.E s.top), top := s.top }) s s.top (Out.Is Z.Γ)
      fun _ v1 m1 e v2 m2 l => x < v1.size ∧ ∃ e' v' m', Ev Z.P Z.X Z.Λ (.code c) (v1.setIfInBounds x (.ptr ⟨m1.size, 0, n, 0⟩))
        (m1.push ⟨.replicate n .unset, true, al, none, 0⟩) e' v' m' l ∧ e = e'.outlive m1.size ∧ v2 = v'.map (·.outlive m1.size) ∧
        m2 = m'.shrink m1.size := by
  cases e : setVar s x (.ptr ⟨.loc (s.top - Z.E.nArg), 0, n, 0, false, none⟩) with
  | none => exact .stuck
  | some s' =>
    intro p
    obtain ⟨R, d, h⟩ := h { s' with objs := s.objs.set s.top ⟨al, true, n, [.junk n]⟩, top := s.top + 1 } p
    refine ⟨fun r => ∃ o t, R (r.1, o, t, r.2.2.2) ∧ r.2.1 = o.outlive Z.E s.top ∧
      r.2.2.1 = { t with vars := t.vars.map (·.outlive Z.E s.top), top := s.top }, ?_, fun k m0 σ v m Φ g _ rel c => ?_⟩
    · rintro q ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨a, s', x, rfl, rfl⟩ ⟨a', s'', y, rfl, rfl⟩
      cases d q _ _ x y; rfl
    · obtain ⟨lt, rel1⟩ := rel.birth z e
      obtain ⟨l, o, t, p', ρ, b, v', m', r, j, i, rel', top, c'⟩ := h _ m0 σ _ _ Φ () trivial rel1 c
      refine ⟨l, _, _, p', ρ, _, _, _, ⟨o, t, r, rfl, rfl⟩, ⟨lt, b, v', m', j, rfl, rfl, rfl⟩, ?_, ?_, rfl, c'⟩
      · rw [rel.size.2]; exact i.outlive rel.ok rel.size.1
      · rw [rel.size.2]
        refine rel'.pop rel.size.1 (by rw [top]; exact Nat.le_succ _) ⟨by simp [rel'.vars.1], fun y a ha => ?_⟩
        rw [List.getElem?_map] at ha
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 ha
        have lt : y < v'.size := rel'.vars.1 ▸ (List.getElem?_eq_some_iff.1 ha').1
        have := (rel'.vars.2 y a' ha').outlive rel.ok rel.size.1
        simpa [Array.getD, lt] using this

theorem args_step {a r s} {run : K → Tree} {rest : S → (List V → S → Tree) → Tree} (h : Does Z a s run)
    (hr : ∀ s, SimT Z (fun _ (_ : Unit) => True) (rest s) s s.top (fun σ l x => Vals Z.Γ σ l x ∧ Val.unset ∉ x)
      fun _ v m x v' m' e => closed r = true ∧ Ev Z.P Z.X Z.Λ (.list (arguments r)) v m (.ok x) v' m' e) :
    SimT Z (fun _ (_ : Unit) => True) (fun f => run <| on (fun _ _ => .stuck 33) fun v s => match v with
      | .void | .top => .stuck 33
      | v => rest s fun l s => f (v :: l) s) s s.top (fun σ l x => Vals Z.Γ σ l x ∧ Val.unset ∉ x)
      fun _ v m x v' m' e => closed (.arg a r) = true ∧ Ev Z.P Z.X Z.Λ (.list (arguments (.arg a r))) v m (.ok x) v' m' e := by
  refine SimT.bind (run2 := fun o s f => on (fun _ _ => .stuck 33) (fun v s => match v with
      | .void | .top => .stuck 33
      | v => rest s fun l s => f (v :: l) s) o s) (fun _ _ _ h => h) h fun o s' top => ?_
  have go (w : V) (set : ∀ σ x, w.Is Z.Γ σ x → x ≠ .unset) : SimT Z (fun σ (g : Unit × End) => True ∧ (Out.ok w).Is Z.Γ σ g.2)
      (fun f => rest s' fun l s => f (w :: l) s) s' s.top (fun σ l x => Vals Z.Γ σ l x ∧ Val.unset ∉ x)
      (After Z (fun _ => Ev Z.P Z.X Z.Λ (.code a)) fun _ v m x v' m' e =>
        closed (.arg a r) = true ∧ Ev Z.P Z.X Z.Λ (.list (arguments (.arg a r))) v m (.ok x) v' m' e) := by
    refine SimT.bind (run2 := fun l s f => f (w :: l) s) (Is1 := fun σ l x => Vals Z.Γ σ l x ∧ Val.unset ∉ x)
      (J1 := fun _ v m x v' m' e => closed r = true ∧ Ev Z.P Z.X Z.Λ (.list (arguments r)) v m (.ok x) v' m' e)
      (fun _ _ _ ⟨_, x, e, i⟩ => ⟨trivial, x, e, i.mono⟩)
      (((hr s').at top).imp fun _ _ _ => ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, j⟩⟩) fun l s2 top2 => ?_
    refine .pure [] top2 fun _ σ v m g ⟨⟨_, x, e, i⟩, vs, un⟩ rel => ⟨x :: g.2, v, m, fun _ _ _ ⟨hl, j2⟩ _ _ _ j1 => ?_,
      ⟨.more i vs, by simp [un, (set σ x i).symm]⟩, rel⟩
    rw [e] at j1
    exact ⟨hl, .cons j1 j2⟩
  cases o with
  | ok w => cases w with
    | void => exact .stuck
    | top => exact .stuck
    | k n => exact go _ fun _ _ i => by cases i; simp
    | sym l => exact go _ fun _ _ i => by rw [i.1]; simp
    | ptr p => exact go _ fun _ _ i => by rw [i.1]; simp
    | far p => exact go _ fun _ _ i => by rw [i.1]; simp [Ctx.link]
    | fn f => exact go _ fun _ _ i => by cases i; simp
  | _ => exact .stuck

theorem leaf_sound {c s o} {e : Except Jump Val} (ho : operands c = some []) (ha : ∀ st, action c [] st = some (e, st))
    (hi : ∀ σ, Out.Is Z.Γ σ o (e.map ([·]))) : Does Z c s fun k => k o s :=
  .pure [] rfl fun _ σ v m _ _ rel => ⟨_, v, m, .op (l1 := []) (l2 := []) ho .nil (ha _), hi σ, rel⟩

mutual
theorem exec_sound {call : Calls} (hc : CallsOk Z call) : ∀ (c : Code) (s : S), Does Z c s (exec Z.E call c s)
  | .unset, s => leaf_sound (e := .ok .unset) rfl (fun _ => rfl) fun _ => ⟨_, rfl, rfl⟩
  | .num x, s => leaf_sound (e := .ok (.int x)) rfl (fun _ => rfl) fun _ => ⟨_, rfl, rfl⟩
  | .fn f, s => leaf_sound (e := .ok (.fn f)) rfl (fun _ => rfl) fun _ => ⟨_, rfl, rfl⟩
  | .brk, s => leaf_sound (e := .error .brk) rfl (fun _ => rfl) fun _ => rfl
  | .cont, s => leaf_sound (e := .error .cont) rfl (fun _ => rfl) fun _ => rfl
  | .glob g, s => op_sound [] rfl (by simp) (fun | [], s => _ | _, _ => fun _ => .stuck 0)
      fun | [], _ => acts_glob | _ :: _, _ => SimT.stuck
  | .get x, s => op_sound [] rfl (by simp) (fun | [], s => _ | _, _ => fun _ => .stuck 0)
      fun | [], _ => acts_get | _ :: _, _ => SimT.stuck
  | .set x a, s => op_sound [(a, exec Z.E call a)] rfl (by simpa using exec_sound hc a) (fun | [a], s => _ | _, _ => fun _ => .stuck 0)
      fun | [_], _ => acts_set | [], _ | _ :: _ :: _, _ => SimT.stuck
  | .cast f t a, s => op_sound [(a, exec Z.E call a)] rfl (by simpa using exec_sound hc a) (fun | [a], s => _ | _, _ => fun _ => .stuck 0)
      fun | [_], _ => acts_cast | [], _ | _ :: _ :: _, _ => SimT.stuck
  | .load n a, s => op_sound [(a, exec Z.E call a)] rfl (by simpa using exec_sound hc a) (fun | [a], s => _ | _, _ => fun _ => .stuck 0)
      fun | [_], _ => acts_load | [], _ | _ :: _ :: _, _ => SimT.stuck
  | .bin o t a b, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b)] rfl (by simpa using ⟨exec_sound hc a, exec_sound hc b⟩)
      (fun | [a, b], s => _ | _, _ => fun _ => .stuck 0) fun | [_, _], _ => acts_bin | [], _ | [_], _ | _ :: _ :: _ :: _, _ => SimT.stuck
  | .step z t a b, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b)] rfl (by simpa using ⟨exec_sound hc a, exec_sound hc b⟩)
      (fun | [a, b], s => _ | _, _ => fun _ => .stuck 0) fun | [_, _], _ => acts_step | [], _ | [_], _ | _ :: _ :: _ :: _, _ => SimT.stuck
  | .narrow a b, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b)] rfl (by simpa using ⟨exec_sound hc a, exec_sound hc b⟩)
      (fun | [a, b], s => _ | _, _ => fun _ => .stuck 0) fun | [_, _], _ => acts_narrow | [], _ | [_], _ | _ :: _ :: _ :: _, _ => SimT.stuck
  | .store n a b, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b)] rfl (by simpa using ⟨exec_sound hc a, exec_sound hc b⟩)
      (fun | [a, b], s => _ | _, _ => fun _ => .stuck 0) fun | [_, _], _ => acts_store | [], _ | [_], _ | _ :: _ :: _ :: _, _ => SimT.stuck
  | .copy o a b d, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b), (d, exec Z.E call d)] rfl
      (by simpa using ⟨exec_sound hc a, exec_sound hc b, exec_sound hc d⟩) (fun | [a, b, d], s => _ | _, _ => fun _ => .stuck 0)
      fun | [_, _, _], _ => acts_copy | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => SimT.stuck
  | .fill a b d, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b), (d, exec Z.E call d)] rfl
      (by simpa using ⟨exec_sound hc a, exec_sound hc b, exec_sound hc d⟩) (fun | [a, b, d], s => _ | _, _ => fun _ => .stuck 0)
      fun | [_, _, _], _ => acts_fill | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => SimT.stuck
  | .apart a b d e, s => op_sound [(a, exec Z.E call a), (b, exec Z.E call b), (d, exec Z.E call d), (e, exec Z.E call e)] rfl
      (by simpa using ⟨exec_sound hc a, exec_sound hc b, exec_sound hc d, exec_sound hc e⟩)
      (fun | [a, b, d, e], s => _ | _, _ => fun _ => .stuck 0)
      fun | [_, _, _, _], _ => acts_apart | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ => SimT.stuck
  | .ret a, s => then_on (f := fun v s k => k (.ret v) s) (fun _ _ _ h => h) (exec_sound hc a s)
      (fun _ _ _ _ _ _ _ j => .opJump rfl (.consJump j)) rfl fun w s' top => .pure [] top fun _ _ v m g p rel =>
        ⟨.error (.ret g.2), v, m, fun _ _ _ j => Ev.op (e := .error (.ret g.2)) (l2 := []) rfl (.cons j .nil) rfl, ⟨_, rfl, p.2⟩, rel⟩
  | .seq a b, s => then_on (f := fun _ s k => exec Z.E call b s k) (fun _ _ _ h => h) (exec_sound hc a s)
      (fun _ _ _ _ _ _ _ j => .jump (.inl ⟨_, rfl⟩) j) rfl fun w s' top => ((exec_sound hc b s').at top).imp fun _ _ _ =>
        ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, fun _ _ _ j1 => .seq j1 j⟩⟩
  | .ite c a b, s => by
    refine then_on (f := fun c s k => match c with
      | .sym _ => joined Z.E (.branch a b) s (fun s k => truth c s (exec Z.E call a · k) (exec Z.E call b · k)) k
      | _ => truth c s (exec Z.E call a · k) (exec Z.E call b · k)) (fun _ _ _ h => h) (exec_sound hc c s)
      (fun _ _ _ _ _ _ _ j => .jump (.inr (.inl ⟨_, _, rfl⟩)) j) rfl fun w s' top => ?_
    have arm (d : Code) (t : Bool) (e : d = if t then a else b) (h : ∀ s, Does Z d s (exec Z.E call d s)) (u : S) (tu : u.top = s.top) :
        SimT Z (fun σ (g : Unit × Val) => (True ∧ w.Is Z.Γ σ g.2) ∧ g.2.truth = some t) (exec Z.E call d u) u s.top (Out.Is Z.Γ)
          fun g v1 m1 e v2 m2 l2 => ∀ v m l1, Ev Z.P Z.X Z.Λ (.code c) v m (.ok [g.2]) v1 m1 l1 →
            Ev Z.P Z.X Z.Λ (.code (.ite c a b)) v m e v2 m2 (l2 ++ l1) := by
      refine (((h u).at tu).also [.turn t]).imp fun _ g p => ⟨(), trivial, fun _ _ x _ _ _ _ _ i ⟨l, hl, j⟩ => ⟨x, i, fun _ _ _ j1 => ?_⟩⟩
      rw [hl, List.append_assoc]; exact .ite j1 p.2 (e ▸ j)
    have both (u : S) (tu : u.top = s.top) := truth_sound (c := w) (s := u) (fun _ _ p => p.2)
      (fun s2 t2 => arm a true rfl (exec_sound hc a) s2 (t2.trans tu)) fun s2 t2 => arm b false rfl (exec_sound hc b) s2 (t2.trans tu)
    cases w with
    | sym l => exact SimT.joined (both (tick s' 1) top)
    | _ => exact both s' top
  | .scope x n al body, s => by
    refine then_on (f := fun m s k => match m with
      | .k m => bif Nat.beq al 0 then .stuck 25 else orStuck 24 (setVar s x (.ptr ⟨.loc (s.top - Z.E.nArg), 0, m, 0, false, none⟩)) fun s' =>
        exec Z.E call body { s' with objs := s.objs.set s.top ⟨al, true, m, [.junk m]⟩, top := s.top + 1 } fun o t =>
          k (o.outlive Z.E s.top) { t with vars := t.vars.map (·.outlive Z.E s.top), top := s.top }
      | _ => .stuck 25) (fun _ _ _ h => h) (exec_sound hc n s)
      (fun _ _ _ _ _ _ _ j => .jump (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) j) rfl fun w s' top => ?_
    cases w with
    | k m =>
      cases e : Nat.beq al 0
      · refine (((scope_sound (exec_sound hc body) (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e))).at top).also [.word m]).imp
          fun _ g p => ⟨(), trivial, fun _ _ x _ _ _ _ _ i ⟨l, hl, lt, e', v', m', j, e1, e2, e3⟩ => ⟨x, i, fun _ _ _ j1 => ?_⟩⟩
        rw [show g.2 = _ from p.2] at j1
        rw [hl, List.append_assoc, e1, e2, e3]; exact .scope j1 lt j
      · exact .stuck
    | _ => exact .stuck
  | .loop b n, s => loop_sound (exec_sound hc b) (exec_sound hc n) s
  | .call f a, s => by
    refine then_on (f := fun f s k => execs Z.E call a s fun args s => match f with
      | .fn f => match Z.E.pick f (consts args) with
        | some tag => bySig Z.E tag args s fun v s => k (.ok v) s
        | none => call f args s k
      | _ => .stuck 31) (fun _ _ _ h => h) (exec_sound hc f s)
      (fun _ _ _ _ _ _ _ j => .jump (.inr (.inr (.inr ⟨_, rfl⟩))) j) rfl fun w s' top => ?_
    refine SimT.bind (run2 := fun args s k => match (generalizing := false) w with
      | .fn f => match Z.E.pick f (consts args) with
        | some tag => bySig Z.E tag args s fun v s => k (Out.ok v) s
        | none => call f args s k
      | _ => .stuck 31) (Is1 := fun σ l x => Vals Z.Γ σ l x ∧ Val.unset ∉ x)
      (J1 := fun _ v m x v' m' e => closed a = true ∧ Ev Z.P Z.X Z.Λ (.list (arguments a)) v m (.ok x) v' m' e)
      (fun _ _ _ p => ⟨trivial, p.2.mono⟩) (((execs_sound hc a s').at top).imp fun _ _ _ =>
        ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, j⟩⟩) fun args s2 top2 => ?_
    cases w with
    | fn g =>
      have : SimT Z (Vals Z.Γ · args) (fun k => match Z.E.pick g (consts args) with
          | some tag => bySig Z.E tag args s2 fun v s => k (Out.ok v) s
          | none => call g args s2 k) s2 s2.top (Out.Is Z.Γ) fun x => Ev Z.P Z.X Z.Λ (.call g x) := by
        cases e : Z.E.pick g (consts args) with
        | none => exact hc g args s2
        | some tag =>
          exact SimT.bind (run2 := fun v s k => k (Out.ok v) s) (fun _ _ _ h => h.mono) (bySig_sound e) fun r s3 top3 =>
            .pure [] top3 fun _ _ v m x p rel => ⟨.ok [x.2], v, m, fun _ _ _ j => j, ⟨_, rfl, p.2⟩, rel⟩
      refine (this.at top2).imp fun _ x p => ⟨x.2, p.2.1, fun _ _ y _ _ _ _ _ i j => ⟨y, i, fun _ _ _ ⟨hl, j2⟩ _ _ _ j1 => ?_⟩⟩
      rw [show x.1.2 = _ from p.1.2] at j1
      rw [List.append_assoc]; exact .call j1 hl j2 p.2.2 j
    | _ => exact .stuck
  | .alloca _, _ | .nil, _ | .arg .., _ | .stop, _ => .stuck

theorem execs_sound {call : Calls} (hc : CallsOk Z call) : ∀ (c : Code) (s : S),
    SimT Z (fun _ (_ : Unit) => True) (execs Z.E call c s) s s.top (fun σ l x => Vals Z.Γ σ l x ∧ Val.unset ∉ x)
      fun _ v m x v' m' e => closed c = true ∧ Ev Z.P Z.X Z.Λ (.list (arguments c)) v m (.ok x) v' m' e
  | .nil, s => .pure [] rfl fun _ _ v m _ _ rel => ⟨[], v, m, ⟨rfl, .nil⟩, ⟨.nil, by simp⟩, rel⟩
  | .arg a r, s => args_step (exec_sound hc a s) (execs_sound hc r)
  | .unset, _ | .num _, _ | .fn _, _ | .glob _, _ | .get _, _ | .set .., _ | .bin .., _ | .cast .., _ | .step .., _ | .narrow .., _
  | .load .., _ | .store .., _ | .copy .., _ | .fill .., _ | .apart .., _
  | .alloca _, _ | .scope .., _ | .seq .., _ | .ite .., _ | .loop .., _ | .brk, _ | .cont, _ | .ret _, _ | .call .., _ | .stop, _ => .stuck
end

theorem frame_vars {Γ σ args x} (h : Vals Γ σ args x) (n : Nat) :
    (x.toArray ++ Array.replicate n Val.unset).size = (args ++ List.replicate n V.void).length ∧ ∀ (i : Nat) (a : V),
      (args ++ List.replicate n V.void)[i]? = some a → a.Is Γ σ ((x.toArray ++ Array.replicate n Val.unset).getD i .unset) := by
  refine ⟨by simp [h.1], fun i a ha => ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  rw [List.getElem?_append] at ha
  split at ha <;> rename_i c
  · have c' : i < x.length := h.1 ▸ c
    have : (a, x[i]) ∈ args.zip x := List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zip_eq_some, ha, c']⟩
    simpa [c'] using h.2 _ this
  · have c' : ¬ i < x.length := h.1 ▸ c
    obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? ha)
    simp only [List.size_toArray, c', ite_false, Array.getElem?_replicate]
    split <;> rfl

theorem enter_sound {call f F args s} (hc : CallsOk Z call) (hf : Z.P.funcs.lookup f = some F) :
    SimT Z (Vals Z.Γ · args) (enter Z.E call f F args s) s s.top (Out.Is Z.Γ) fun x => Ev Z.P Z.X Z.Λ (.call f x) := by
  unfold enter
  cases e : Nat.beq args.length F.params && Nat.ble F.params F.vars
  · exact .stuck
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at e
  refine SimT.joined fun p => ?_
  obtain ⟨R, d, h⟩ := exec_sound hc F.body { tick s 1 with vars := args ++ List.replicate (F.vars - F.params) .void } p
  refine ⟨fun r => ∃ l o u, R (l, o, u, r.2.2.2) ∧ r.1 = l ++ [.call f []] ∧ r.2.2.1 = { u with vars := s.vars, top := s.top } ∧
    r.2.1 = match o with | .ret v => .ok (v.outlive Z.E s.top) | _ => .ok .void, ?_, fun k m0 σ v m Φ x vs rel c => ?_⟩
  · rintro q ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨_, a, s', x, rfl, rfl, rfl⟩ ⟨_, a', s'', y, rfl, rfl, rfl⟩
    cases d q _ _ x y; rfl
  · obtain ⟨l, o, u, p', ρ, b, v', m', r, j, i, rel', top, c'⟩ := h _ m0 σ _ m Φ () trivial (rel.vars' (frame_vars vs _)) c
    have rel2 := rel'.pop (l := s.vars) (w := v) rel.size.1 (Nat.le_of_eq top.symm) ⟨rel.vars.1, fun y a ha => (rel.vars.2 y a ha).mono⟩
    rw [← rel.size.2] at rel2
    cases o with
    | ok a =>
      obtain ⟨y, rfl, -⟩ := i
      exact ⟨_, _, _, p', ρ, _, v, _, ⟨l, _, u, r, rfl, rfl, rfl⟩, .inside hf (vs.1 ▸ e.1) e.2 j rfl, ⟨_, rfl, rfl⟩, rel2, rfl, c'⟩
    | ret a =>
      obtain ⟨y, rfl, i⟩ := i
      exact ⟨_, _, _, p', ρ, _, v, _, ⟨l, _, u, r, rfl, rfl, rfl⟩, .inside hf (vs.1 ▸ e.1) e.2 j rfl,
        ⟨_, rfl, rel.size.2 ▸ i.outlive rel.ok rel.size.1⟩, rel2, rfl, c'⟩
    | _ => exact c'.elim

theorem calls_sound : ∀ (fs : List (String × Func)), (∀ e ∈ fs, Z.P.funcs.lookup e.1 = some e.2) → CallsOk Z (calls Z.E fs)
  | [], _, _, _, _ => .stuck
  | (g, F) :: r, h, f, args, s => by
    have ih := calls_sound r fun e he => h e (List.mem_cons_of_mem _ he)
    by_cases e : f = g
    · have := enter_sound (args := args) (s := s) ih (e ▸ h (g, F) (List.mem_cons_self ..) : Z.P.funcs.lookup f = some F)
      refine (?_ : calls Z.E ((g, F) :: r) f args s = _) ▸ this
      funext k; simp [calls, e]
    · refine (?_ : calls Z.E ((g, F) :: r) f args s = _) ▸ ih f args s
      funext k; simp [calls, e]

theorem whole_core {ι : Type} {E : Env} {P X Λ} {M : ι → List Nat → Meaning} {fs : List (String × Func)} {f F} {g0 g : Sig} (ω : Option (Nat → Obs))
    (hE : E.All P X Λ M (ω.isSome = true)) (hfs : ∀ e ∈ fs, P.funcs.lookup e.1 = some e.2) (hf : P.funcs.lookup f = some F)
    (like : Like g0 g) (n : Nat) (args : List Val) :
    ∃ R : List Event → Prop, Det ω R ∧ ∀ w (μ : Meaning) (m : Mem) ins, m.size = n → P.Loaded m → g.Fits m args → g.Plain m args → g.inCells m args = ins.map cells →
      (ins.map (·.length) = g.inSizes → Calm (M w) ω (whole E fs g0 F) ins 0 fun c outs _ => if c = 0 then μ.post ins outs else μ.fails ins) →
      ∃ v m' l, Ev P (X w) (Λ w) (.call f args) #[] m (.ok [v]) #[] m' l ∧ R l ∧
        ((∃ outs, μ.post ins outs ∧ g.outCells m' args v = outs.map cells ∧
          if g.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨ v = .int 0 ∧ μ.fails ins ∧ g.Spared args m m') ∧
        m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
        ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell (m'.cell b o) := by
  let Z : Scene := ⟨E, P, ι, X, Λ, M, ω, ctxOf g0 g n args, hE⟩
  let s := (start g0.params 0 ⟨[], .nil, g0.params.length, 0, 1, []⟩).getD default
  obtain ⟨R, d, h⟩ := exec_sound (calls_sound (Z := Z) fs hfs) F.body { s with vars := s.vars ++ List.replicate (F.vars - F.params) .void } 0
  refine ⟨fun l => ∃ l' r, R (l', r) ∧ l = l' ++ [.call f []], ?_, fun w μ m ins hn ld fits plain hi c => ?_⟩
  · rintro q _ _ ⟨_, _, x, rfl⟩ ⟨_, _, y, rfl⟩
    cases d q _ _ x y; rfl
  subst hn
  replace c := c (sizes_of fits hi)
  unfold whole at c
  cases es : start g0.params 0 ⟨[], .nil, g0.params.length, 0, 1, []⟩ with
  | none => rw [es] at c; exact c.elim
  | some s0 =>
    obtain rfl : s = s0 := by simp [s, es]
    rw [es] at c
    simp only [orStuck] at c
    cases e : Nat.beq E.nArg g0.params.length && Nat.beq F.params g0.params.length && Nat.ble F.params F.vars &&
      g0.params.all filled <;> rw [e] at c
    · exact c.elim
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at e
    obtain ⟨-, top0, rel⟩ := start_sound (n := F.vars - F.params) like e.1.1.1 ld fits plain hi es
    obtain ⟨l, o, u, p', ρ, b, v', m', r, j, i, rel', top, c'⟩ := @h ⟨w⟩ _ m ins _ m _ () trivial rel c
    have len : args.length = F.params := by rw [fits.1, like.2.1, e.1.1.2]
    have fin (a x) (i : V.Is Z.Γ (ins ++ ρ) a x) (val : b.value = some x) (c' : Calm (M w) ω (finish g0 a u) (ins ++ ρ) p'
        fun c outs _ => if c = 0 then μ.post ins outs else μ.fails ins) := by
      obtain ⟨res, size, rest⟩ := finish_sound like e.1.1.1 fits e.2 (top.trans top0) rel' i c'
      have ev := Ev.inside (v := #[]) hf len e.1.2 j val
      have : x.outlive m.size = x := by
        rcases res with ⟨_, _, _, st⟩ | ⟨rfl, _⟩
        · split at st
          · obtain ⟨_, _, rfl⟩ := st; rfl
          · subst st; rfl
        · rfl
      rw [this, Mem.shrink_of_le _ _ (Nat.le_of_eq size)] at ev
      exact (⟨x, m', _, ev, ⟨l, _, r, rfl⟩, by simpa using res, size, rest⟩ : ∃ v m' l, Ev P (X w) (Λ w) (.call f args) #[] m (.ok [v]) #[] m' l ∧
        (∃ l' r, R (l', r) ∧ l = l' ++ [.call f []]) ∧
        ((∃ outs, μ.post ins outs ∧ g.outCells m' args v = outs.map cells ∧
          if g.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨ v = .int 0 ∧ μ.fails ins ∧ g.Spared args m m') ∧
        m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
        ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell (m'.cell b o))
    cases o with
    | ok a => obtain ⟨y, rfl, -⟩ := i; exact fin .void .unset rfl rfl c'
    | ret a => obtain ⟨y, rfl, i⟩ := i; exact fin a y i rfl c'
    | _ => exact c'.elim

theorem whole_sound {E : Env} {P X Λ M} {fs : List (String × Func)} {f F} {μ : Meaning} {g : Sig} (hE : E.Ok P X Λ M False)
    (hfs : ∀ e ∈ fs, P.funcs.lookup e.1 = some e.2) (hf : P.funcs.lookup f = some F) (like : Like μ.sig g)
    (h : ∀ ins, ins.map (·.length) = g.inSizes → μ.pre ins → Good M (whole E fs μ.sig F) ins fun c outs =>
      if c = 0 then μ.post ins outs else μ.fails ins) :
    Serves P X Λ f { μ with sig := g } := fun m args ins ld fits plain hi pre => by
  obtain ⟨R, -, k⟩ := whole_core none (by simpa using hE.all) hfs hf like m.size args
  obtain ⟨v, m', l, ev, -, x⟩ := k () μ m ins rfl ld fits plain hi fun e => (h ins e pre).calm
  exact ⟨v, m', l, ev, trivial, x⟩

theorem whole_blind {ι α : Type} {E : Env} {P X Λ} {M : ι → List Nat → Meaning} {fs : List (String × Func)} {f F} {μ : ι → Meaning} {g0 g : Sig}
    (hE : E.All P X Λ M True) (hfs : ∀ e ∈ fs, P.funcs.lookup e.1 = some e.2) (hf : P.funcs.lookup f = some F) (like : Like g0 g)
    (look : ι → List Bytes → α) (ω : α → Nat → Obs)
    (h : ∀ w ins, ins.map (·.length) = g.inSizes → (μ w).pre ins →
      Calm (M w) (some (ω (look w ({ μ w with sig := g }.seen ins)))) (whole E fs g0 F) ins 0 fun c outs _ =>
        if c = 0 then (μ w).post ins outs else (μ w).fails ins) :
    ∃ shown : Nat → List Val → α → List Event, ∀ w,
      ServesWith P (X w) (Λ w) f { μ w with sig := g } fun n a s l => l = shown n a (look w s) := by
  obtain ⟨R, hR⟩ := Classical.skolem.1 fun n => Classical.skolem.1 fun args => Classical.skolem.1 fun s =>
    whole_core (some (ω s)) (by simpa using hE) hfs hf like n args
  classical
  refine ⟨fun n a s => if e : ∃ l, R n a s l then e.choose else [], fun w m args ins ld fits plain hi pre => ?_⟩
  obtain ⟨v, m', l, ev, r, x⟩ := (hR m.size args _).2 w (μ w) m ins rfl ld fits plain hi fun e => h w ins e pre
  refine ⟨v, m', l, ev, ?_, x⟩
  have e : ∃ l, R m.size args _ l := ⟨l, r⟩
  simp only [dite_eq_left e]
  exact (hR _ _ _).1 rfl _ _ r e.choose_spec

theorem whole_steady {E : Env} {P X Λ M} {fs : List (String × Func)} {f F} {μ : Meaning} {g : Sig} (hE : E.Ok P X Λ M True)
    (hfs : ∀ e ∈ fs, P.funcs.lookup e.1 = some e.2) (hf : P.funcs.lookup f = some F) (like : Like μ.sig g)
    (ω : List Bytes → Nat → Obs)
    (h : ∀ ins, ins.map (·.length) = g.inSizes → μ.pre ins →
      Calm M (some (ω ({ μ with sig := g }.seen ins))) (whole E fs μ.sig F) ins 0 fun c outs _ =>
        if c = 0 then μ.post ins outs else μ.fails ins) :
    Steady P X Λ f { μ with sig := g } :=
  (whole_blind (μ := fun _ => μ) hE.all hfs hf like (fun _ s => s) ω fun _ => h).imp fun _ k => k ()

end PQ.Top
