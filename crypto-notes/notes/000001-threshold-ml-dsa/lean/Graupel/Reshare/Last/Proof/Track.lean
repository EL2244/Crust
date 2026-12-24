import Graupel.Proof.Resharing.OutReal
import Graupel.Reshare.Last.Statement
open Common.Hop
/-! # The test of the last tags: what each call and each step change in the stores -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Tab avg avg_pure laws right)
open Common.Hop (val raise)
open Common (Nothing Layer Game via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono avg_serve)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α β : Type} {V : Z → Type} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## Calls -/
/-- Capsules, the keys of runs and the tags on handles stay. -/
def Still (v v' : Vault L CT) : Prop := v'.caps = v.caps ∧ (∀ s, (v'.ring s).sent = (v.ring s).sent ∧ (v'.ring s).made = (v.ring s).made) ∧
  ∀ n x, x.name = .stored → ((n, x) ∈ v'.sent ↔ (n, x) ∈ v.sent)
theorem Still.refl (v : Vault L CT) : Still v v := ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => .rfl⟩
theorem Still.trans {u v w : Vault L CT} (a : Still u v) (b : Still v w) : Still u w :=
  ⟨b.1.trans a.1, fun s => ⟨(b.2.1 s).1.trans (a.2.1 s).1, (b.2.1 s).2.trans (a.2.1 s).2⟩, fun n x e => (b.2.2 n x e).trans (a.2.2 n x e)⟩
def naming (me k : Number) (tid : Digest) (both : Prop) (c got : CT) : Name L CT :=
  .made (min me k) (max me k) tid (if me < k then c else got) (if me < k then got else c) (if both then none else some (me < k))
/-- What a call of machine s with the answer y does to the stores. -/
def Eff (s : Seat L) : (x : KeyCall L kem.CT) → x.Ans → Vault L kem.CT → Vault L kem.CT → Prop
  | .send r _ _ k _ d, c, v, v' => v'.caps = (if s ∉ C ∧ d ∉ C then (d, c) :: v.caps else v.caps) ∧ v'.sent = v.sent ∧
      ∃ h : Hidden L kem.CT, (h.isRight ↔ s ∉ C ∧ d ∉ C) ∧
        v'.ring = update v.ring s { v.ring s with sent := put (v.ring s).sent r k (some (c, h, d)) }
  | .link r me k tid got, _, v, v' => v'.caps = v.caps ∧ v'.sent = v.sent ∧ (s ∉ C → me ≠ k → ∀ c h d, (v.ring s).sent r k = some (c, h, d) →
      ∃ key : Hidden L kem.CT, key.getRight? = (if h.isRight then some (naming me k tid ((s, got) ∈ v.caps) c got) else none) ∧
        v'.ring = update v.ring s { v.ring s with sent := put (v.ring s).sent r k none, made := put (v.ring s).made r k key })
  | .tag _ x, _, v, v' => x.name ≠ .stored → Still v v'
  | _, _, v, v' => Still v v'
theorem vault_eff (strict) (m : Means L kem V) (s x v) : Leaves (fun y => Eff C s x y.1 v y.2) (vault F C 6 strict m (s, x) v) := by
  cases x <;> simp only [vault]
  case send r me fresh k tid d => exact leaves_map _ fun _ => ⟨rfl, rfl, _, by split_ifs with h <;> simp_all, rfl⟩
  case link r me k tid got =>
    cases e : ((v.ring s).sent r k).filter fun _ => s ∉ C with
    | none => exact ⟨rfl, rfl, fun hs _ _ _ _ u => by simp [u, hs] at e⟩
    | some y =>
      obtain ⟨c, h, d⟩ := y
      refine leaves_then (P := fun key => me ≠ k → key.getRight? =
        if h.isRight then some (naming me k tid ((s, got) ∈ v.caps) c got) else none) ?_ fun key u => ⟨rfl, rfl, fun _ ne _ _ _ e' => ?_⟩
      · dsimp only
        by_cases a : 5 ≤ 6 ∧ h.isRight ∧ me ≠ k
        · rw [if_pos a, if_pos a.2.1]; exact fun _ => by simp only [naming, Sum.getRight?]; congr!
        · rw [if_neg a]
          have out (y : Key) (ne : me ≠ k) : (Sum.inl y : Hidden L kem.CT).getRight? =
              if h.isRight then some (naming me k tid ((s, got) ∈ v.caps) c got) else none := (if_neg fun b => a ⟨by decide, b, ne⟩).symm
          generalize (if h.isRight then some _ else none) = want at out ⊢
          split_ifs <;> exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
            leaves_bind (leaves_true _) fun _ _ => out _
      · cases (Option.filter_eq_some_iff.1 e).1.symm.trans e'
        exact ⟨key, u ne, rfl⟩
  case tag ref x =>
    refine leaves_map _ fun _ ne => ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun n x' e => ?_⟩
    cases ((v.ring s).key ref).getRight? <;> simp
    rintro - rfl; exact (ne e).elim
  case test => split_ifs; exacts [Still.refl _, leaves_map _ fun _ => Still.refl _]
  case keep =>
    refine leaves_map _ fun _ => ⟨rfl, fun j => ?_, fun _ _ _ => .rfl⟩
    by_cases e : j = s
    · subst e; simp
    · simp [e]
  all_goals exact leaves_map _ fun _ => Still.refl _

/-! ## Runs of code -/
variable (s : Seat L)
/-- Each run of the code of machine s from v ends in a value and stores that meet P. -/
def Trk : Steps E L kem.CT α → Vault L kem.CT → (α → Vault L kem.CT → Prop) → Prop
  | .ret a, v, P => P a v
  | .draw q k, v, P => ∀ b ∈ q.support, Trk (k b) v P
  | .ask (.oracle _) k, v, P => ∀ y, Trk (k y) v P
  | .ask (.hash x) k, v, P => Trk (k (F.hash x)) v P
  | .ask (.key x) k, v, P => ∀ y v', Eff C s x y v v' → Trk (k y) v' P
variable {F C s} {p : Steps E L kem.CT α} {v : Vault L kem.CT} {P P' : α → Vault L kem.CT → Prop}
theorem Trk.bind {f : α → Steps E L kem.CT β} {P' : β → Vault L kem.CT → Prop} (h : Trk F C s p v P)
    (h' : ∀ a v', P a v' → Trk F C s (f a) v' P') : Trk F C s (p >>= f) v P' := by
  induction p generalizing v with
  | ret a => exact h' a v h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => cases x; exacts [fun y => ih y (h y), ih _ h, fun y t n => ih y (h y t n)]
theorem Trk.map {f : α → β} {P' : β → Vault L kem.CT → Prop} (h : Trk F C s p v P) (h' : ∀ a v', P a v' → P' (f a) v') :
    Trk F C s (f <$> p) v P' := h.bind h'
theorem Trk.mono (h : Trk F C s p v P) (h' : ∀ a v', P a v' → P' a v') : Trk F C s p v P' := id_map p ▸ h.map (f := id) h'
theorem Trk.leaves {S : α → Prop} (h : Trk F C s p v P) (l : Leaves S p) : Trk F C s p v fun a u => P a u ∧ S a := by
  induction p generalizing v with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b m => ih b (h b m) (l b)
  | ask x k ih => cases x; exacts [fun y => ih y (h y) (l y), ih _ h (l _), fun y t n => ih y (h y t n) (l y)]
theorem trk_each {n : ℕ} {f : Fin n → Steps E L kem.CT α} (I : (Fin n → Option α) → Vault L kem.CT → Prop)
    (h : ∀ k y u, y k = none → I y u → Trk F C s (f k) u fun a => I (update y k (some a))) (start : I (fun _ => none) v) :
    Trk F C s (each n f) v fun y => I fun k => some (y k) := by
  induction n generalizing v with
  | zero => show I _ v; convert start using 1
  | succ n ih =>
    refine (h 0 _ v rfl start).bind fun a u one => (ih (fun y => I (Fin.cons (some a) y)) (fun k y u e i => ?_) ?_).bind fun y u all => ?_
    · simpa only [Fin.cons_update] using h k.succ (Fin.cons (some a) y) u e i
    · convert one using 1
      funext k; cases k using Fin.cases <;> simp [Fin.succ_ne_zero]
    · show I _ u
      convert all using 1
      funext k; cases k using Fin.cases <;> rfl
/-- The tags on handles and their tests. -/
def late : Ask E L CT → Bool | .key (.tag _ x) | .key (.test _ x _) => decide (x.name = .stored) | _ => false
def busy : Ask E L CT → Bool | .key (.send ..) | .key (.link ..) => true | x => late x
theorem trk_quiet (q : Law.Calls busy p 0) : Trk F C s p v fun _ => Still v := by
  suffices all : ∀ u, Still v u → Trk F C s p u fun _ => Still v from all v (.refl v)
  induction p with
  | ret a => exact fun _ => id
  | draw q' k ih => exact fun u e b n => ih b (q b n) u e
  | ask x k ih =>
    have q' (y) : Law.Calls busy (k y) 0 := (Nat.zero_sub _) ▸ q.2 y
    have off := q.1
    intro u e
    rcases x with _ | _ | x
    exacts [fun y => ih y (q' y) u e, ih _ (q' _) u e, fun y t n => ih y (q' y) t (e.trans (by
      cases x <;> first | exact n | exact n (by simpa [busy, late] using off) | simp [busy] at off))]
theorem calls_late (q : Law.Calls busy p 0) : Law.Calls late p 0 := by
  induction p with
  | ret => trivial
  | draw _ k ih => exact fun b m => ih b (q b m)
  | ask x k ih =>
    refine ⟨le_trans ?_ q.1, fun y => (Nat.zero_sub _).symm ▸ ih y ((Nat.zero_sub _) ▸ q.2 y)⟩
    rcases x with _ | _ | x
    exacts [le_rfl, le_rfl, by cases x <;> first | exact le_rfl | exact Nat.zero_le _]
theorem Trk.support (G : (z : Oracles ⊕ Spot L kem.CT) → Cells L kem.CT z) {u : Trace E L × Lasting L kem} (h : Trk F C s p u.2.2 P) :
    ∀ y ∈ (fixed G (p.serve (served F cell (keeping F C 1) s) u)).support, P y.1 y.2.2.2 := by
  induction p generalizing u with
  | ret a => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
  | draw q k ih => intro y m; obtain ⟨b, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b n) y m
  | ask x k ih =>
    intro y m
    obtain ⟨a, n, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind G (served F cell (keeping F C 1) s x u) _) ▸ m)
    cases x <;> simp only [served, keeping, fixed_map, fixed_pure] at n
    · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 n; exact ih b (h b) y m
    · rw [(PMF.mem_support_pure_iff ..).1 n] at m; exact ih _ (u := (hashed u.1 _, u.2)) h y m
    · obtain ⟨b, nb, rfl⟩ := (PMF.mem_support_map_iff ..).1 n
      obtain ⟨b', nb', rfl⟩ := (PMF.mem_support_map_iff ..).1 nb
      exact ih _ (u := (_, u.2.1, b'.2)) (h _ _ (leaves_fixed G (vault_eff F C _ _ s _ _) b' nb')) y m

/-! ## The four kinds of steps -/
variable (F C s) (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT)
/-- A reply that the shadow and the record pass over. -/
def Mute : Output ⊕ Reply CT → Prop | .inr (.greeting ..) | .inr (.tags _) | .inr (.stored _) => False | _ => True
def Moves (y : Moved E L kem.CT) : Prop :=
  Mute y.1 ∧ (y.2.runs r = c.runs r ∨ y.2.runs r = .idle ∨ (∃ o rid p b, c.runs r = .joined o rid ∧ y.2.runs r = .added o rid p b) ∨
    ∃ o rid view p w p' w', c.runs r = .weighed o rid view p w ∧ y.2.runs r = .listed o rid view p' w') ∨
  ∃ o rid p b z t w, c.runs r = .added o rid p b ∧ x = .inr (.inr (.bytes z)) ∧ y.1 = .inr (.tags t) ∧
    y.2.runs r = .weighed o rid (F.hash (.inr (.view rid z))) p w
/-- Round 7, once its tests have passed. -/
def storing (o : Role L) (rid view : Digest) (share : RQ) (l : ByParty Values) : Steps E L CT (Reply CT × Core E L) :=
  digestOf (.handle view l) >>= fun handle => keys (.keep r rid handle share (L.n o.q.new)) >>= fun _ =>
  digestOf (.group c.table.toPublished (L.t o.q.new) (L.n o.q.new) handle) >>= fun name =>
  (fun t => (.stored t, { c.put r .idle with
    held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new, c.table, name, share, 0⟩, fun _ => .idle, fun _ => none⟩ })) <$>
    o.tags r o.q.New rid .stored handle
theorem step_cases : (Law.Calls busy (c.step r x) 0 ∧ ∀ v, Trk F C s (c.step r x) v fun y v' => Still v v' ∧ Moves F c r x y) ∨
    (∃ h new S d, x = .inl (.reshare h new (.inr (S, d))) ∧ let q : Request L := ⟨.ofNat _ h.com.label, d, S, .ofNat _ new.label⟩
      c.step r x = Prod.map .inr id <$> greet c r q (if c.seat.1 = q.old then oldNo c.seat.2 else newNo c.seat.2)) ∨
    (∃ o tid n u caps, x = .inr (.inr (.greetings u caps)) ∧ c.runs r = .greeted o tid n ∧ On (o.q.Keyed o.me) caps ∧
      c.step r x = Prod.map .inr id <$> joining c r o tid u caps) ∨
    ∃ o rid view share v l, x = .inr (.inr (.lists l)) ∧ c.runs r = .listed o rid view share v ∧
      c.step r x = Prod.map .inr id <$> storing c r o rid view share l := by
  have calm {p : Steps E L kem.CT (Moved E L kem.CT)} (q : Law.Calls busy p 0) (l : Leaves (Moves F c r x) p) :
      Law.Calls busy p 0 ∧ ∀ v, Trk F C s p v fun y v' => Still v v' ∧ Moves F c r x y := ⟨q, fun _ => (trk_quiet q).leaves l⟩
  have same : Moves F c r x (.inr .refused, c) := .inl ⟨trivial, .inl rfl⟩
  unfold Core.step
  dsimp only
  split
  · exact .inl (calm trivial same)
  · refine .inl ?_
    cases c.held; exact calm trivial same
    exact calm (Law.calls_map.2 (calls_via (k := 0) (calls_none _) fun y => by cases y <;> exact calls_call _ le_rfl))
      (leaves_map _ fun _ => .inl ⟨trivial, .inl rfl⟩)
  · rename_i q e
    split_ifs with ok; swap; exact .inl (calm trivial same)
    cases h : c.role q; exact .inl (calm trivial same)
    obtain ⟨g, new, aux, rfl⟩ := action_start e
    rcases aux with _ | ⟨S, d⟩; · cases e
    simp only [action] at e
    split_ifs at e; cases e
    refine .inr (.inl ⟨g, new, S, d, rfl, ?_⟩)
    unfold Core.role at h
    split_ifs at h with a b <;> cases h
    · rw [if_pos a.1]; rfl
    · rw [if_neg fun u => ok.2.2.ne (u.symm.trans b.1)]; rfl
  · rename_i y e
    obtain rfl : x = .inr (.inr y) := by
      rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, _, _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | (x | _)
      case inr.inr => cases e; rfl
      case inr.inl => cases x <;> cases e
      all_goals first | cases e | (simp only [action] at e; split_ifs at e; cases e)
    have stop : Moves F c r (.inr (.inr y)) (.inr .dropped, c.put r .idle) := .inl ⟨trivial, .inr (.inl (update_self ..))⟩
    revert calm same stop
    unfold advance
    dsimp only
    split
    case h_1 =>
      split_ifs with ok
      exacts [fun _ _ _ => .inr (.inr (.inl ⟨_, _, _, _, _, rfl, ‹c.runs r = _›, ok.2.2, rfl⟩)), fun calm _ stop => .inl (calm trivial stop)]
    case h_6 =>
      split_ifs with ok
      exacts [fun _ _ _ => .inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, ‹c.runs r = _›, rfl⟩)), fun calm _ stop => .inl (calm trivial stop)]
    case h_4 =>
      split_ifs with ok
      swap; exact fun calm _ stop => .inl (calm trivial stop)
      have tags (o : Role L) (P rid view) : Law.Calls busy (o.tags r P rid .weights view : Steps E L kem.CT _) 0 :=
        free_whenever fun _ => free_call (by simp [busy, late, Role.tagIn])
      refine fun _ _ _ => .inl ⟨Law.calls_map.2 (calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
        calls_add (n := 0) (m := 0) (free_call rfl) fun _ => Law.calls_map.2 (tags ..)), fun v w => ?_⟩
      refine Trk.map (P := fun y v' => Still v v' ∧ Moves F c r _ (Prod.map .inr id y)) (Trk.map (trk_quiet (tags ..)) fun _ _ u => ?_)
        fun _ _ => id
      exact ⟨u, .inr ⟨_, _, _, _, _, _, _, ‹c.runs r = _›, rfl, rfl, update_self ..⟩⟩
    case h_7 => exact fun calm same _ => .inl (calm trivial same)
    all_goals
      rename_i now
      refine fun calm _ stop => .inl (calm (Law.calls_map.2 ?_) (leaves_then (P := fun y => Moves F c r _ (Prod.map .inr id y)) ?_ fun _ => id))
      · repeat' first
          | exact calls_pure _ | exact free_call rfl | exact free_whenever fun _ => free_call rfl
          | exact Law.calls_map.2 (free_whenever fun _ => free_call (by simp [busy, late, Role.tagIn]))
          | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
      · repeat' first
          | exact leaves_pure stop | exact leaves_map _ fun _ => stop
          | exact leaves_map _ fun _ => .inl ⟨trivial, .inr (.inl (update_self ..))⟩
          | exact leaves_pure (.inl ⟨trivial, .inr (.inr (.inl ⟨_, _, _, _, now, update_self ..⟩))⟩)
          | exact leaves_pure (.inl ⟨trivial, .inr (.inr (.inr ⟨_, _, _, _, _, _, _, now, update_self ..⟩))⟩)
          | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
end Graupel.Reshare.Out.Late
