import Graupel.Turns.Whole.Proof.QuietControl
/-! Graupel with tokens: the sum of the locks is asked for only after the locks of all honest members. -/
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps Output Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask)
open Graupel.LastMessage (Stays Does sideOk onLeft listed exactTop)
variable {E : Engine} {S : Setup E} (R : Rosters S) (N : Links S) {C : Caps} (g : Bytes → Out) (pk : PK)

def exactSum : (x : Up.Tokens.Sums.Call) → x.Reply E → Prop | .ora z, o => exactTop g pk z o | _, _ => True
def exactAsk : (x : Ask S) → x.Reply → Prop | .sum x .., o => exactSum g pk x o | _, _ => True
/-- The forged message does not have the μ of a moment whose try was closed. made says which calls were made. -/
def SparedSum (o : Output) (made : Up.Tokens.Sums.Call → Prop) : Prop :=
  ∀ f ∈ o, ∀ x m l', made (.moment x) → x.m = some m → made (.close x.τ l') → muOf g pk f.1 ≠ muOf g pk m
/-- A moment comes from an opening, and a close from the locks of all honest members. -/
def Caused (l : List (Op C S)) : Ask S → Prop
  | .sum (.moment x) .. => ∀ m ∈ x.m, ∃ a W, Op.opens a W m ∈ l ∧ x.τ = (W.rid N, a.i)
  | .sum (.close τ _) .. => ∃ W r ls, τ.1 = W.rid N ∧ (∃ k, Sent l W r ls τ.2 k) ∧ ∀ k ∈ W.task.hon R, Sent l W r ls τ.2 k
  | _ => True
def Signed (l : List (Op C S)) (s : Late C S) : Prop :=
  ∀ W r ls i ct c k, (s.sent (.lock W r ls i ct c) k).isSome → Sent l W r ls i k
variable {R N g pk} {l : List (Op C S)} {s : Late C S}
theorem Sent.more {W r ls i k} (h : Sent l W r ls i k) (x) : Sent (x :: l) W r ls i k :=
  let ⟨a, o, l', m, u⟩ := h; ⟨a, o, l', List.mem_cons_of_mem _ m, u⟩
theorem Caused.more {z : Ask S} (h : Caused R N l z) (x) : Caused R N (x :: l) z := by
  rcases z with _ | ⟨_ | _ | _ | _ | _ | _ | _, _, _⟩ | _ | _ | _ <;> try trivial
  · exact fun m u => let ⟨a, W, p, q⟩ := h m u; ⟨a, W, List.mem_cons_of_mem _ p, q⟩
  · exact let ⟨W, r, ls, p, ⟨k, q⟩, t⟩ := h; ⟨W, r, ls, p, ⟨k, q.more x⟩, fun k u => (t k u).more x⟩
theorem Signed.more (h : Signed l s) (x) : Signed (x :: l) s := fun _ _ _ _ _ _ _ u => (h _ _ _ _ _ _ _ u).more x
theorem Signed.note (h : Signed l s) (x : Input S) (a : At S) (u)
    (new : ∀ W r ls i ct c, x = .lock W r ls i ct c → Sent l W r ls i a.party) : Signed l (s.note x a u) :=
    fun W r ls i ct c k v => by
  simp only [Late.note] at v
  by_cases e : Input.lock W r ls i ct c = x
  · subst e; rw [update_self] at v
    by_cases e' : k = a.party
    · exact e' ▸ new _ _ _ _ _ _ rfl
    · rw [update_of_ne e'] at v; exact h _ _ _ _ _ _ _ v
  · rw [update_of_ne e] at v; exact h _ _ _ _ _ _ _ v

abbrev Lowered (c : Ask S → Prop) {α : Type} (P : α → Prop) (p : Lower C S α) : Prop :=
  Does (sideOk (exactAsk g pk)) (onLeft c) P p
variable {c : Ask S → Prop}
theorem does_cell (z) : Lowered (g := g) (pk := pk) c (fun _ => True) (cell (C := C) (S := S) z) := .via (fun _ => .ask trivial) _
theorem does_read (t : State (seals C E)) (st seed) :
    Lowered (g := g) (pk := pk) c (fun _ => True) (t.read (cell (C := C) (S := S)) st seed) := by
  unfold State.read; cases t.place st seed; exacts [trivial, does_cell _]
theorem does_lot (t : State (seals C E)) (p h st b) :
    Lowered (C := C) (g := g) (pk := pk) c (fun _ => True) (t.lot p h st b) := by
  unfold State.lot; split
  · by_cases e : (seals C E).kind st = h.1
    · rw [if_pos e]; exact (Does.sample _).then fun _ => (Does.sample _).then fun _ => trivial
    · rw [if_neg e]; exact .pure trivial
  · exact .pure trivial
attribute [local irreducible] Late.look
theorem does_look (st d) : Lowered (g := g) (pk := pk) c (fun _ => True) (s.look st d) := by
  rcases Classical.em (∃ y h, s.lots.stage h = .opened st (d, y)) with h | h
  · rw [Late.look, dif_pos h]; exact .pure trivial
  · rw [Late.look, dif_neg h]; exact .ask trivial
theorem does_looks (P st L) : Lowered (g := g) (pk := pk) c (fun _ => True) (s.looks P st L) := .each fun k => by
  split_ifs
  · exact does_look ..
  · exact .pure trivial
theorem does_opening (h x) : Lowered (g := g) (pk := pk) c (fun r => r.2.sent = s.sent) (s.opening h x) := by
  refine .over ?_ fun _ => rfl
  unfold State.opens; split; exacts [fun _ => trivial, trivial]
theorem Signed.same {t : Late C S} (h : Signed l s) (e : t.sent = s.sent) : Signed l t := fun W r ls i ct d k v =>
  h W r ls i ct d k (e ▸ v)
theorem does_imitating (T) (x : Op C S) (h : Signed l s) : Lowered (g := g) (pk := pk) (Caused R N (x :: l))
    (fun r => exactOp g pk x r.1 ∧ Signed (x :: l) r.2) (imitating R N T x s) := by
  have h' := h.more x
  cases x with
  | ora z =>
    cases z
    · exact .map (.call (x := Sum.inl (Ask.sum (.ora _) 0 0)) trivial) fun _ u => ⟨u, h'⟩
    · exact .over (does_read ..) fun _ => ⟨trivial, h'⟩
  | pass y =>
    refine .over (.ask (x := Sum.inl y.ask) (by cases y <;> trivial)) fun r => ⟨trivial, h'.same ?_⟩
    rcases y with e | q | ⟨p, ρ⟩
    · cases r <;> rfl
    · cases q <;> first | rfl | rcases r with _ | _ | _ <;> rfl
    · cases r <;> rfl
  | coin r j U =>
    simp only [imitating]
    cases (handle none r).filter _
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | reveal r j U L =>
    simp only [imitating]
    cases handle none r
    · exact ⟨trivial, h'⟩
    refine .bind (P := fun y => y.2.sent = s.sent) ?_ fun y e => (does_opening ..).mono fun r u => ⟨trivial, h'.same (u.trans e)⟩
    unfold Late.piece; dsimp only; split_ifs
    · exact (does_looks ..).then fun _ => (Does.ask (x := Sum.inl (Ask.sum (.more _) _ _)) trivial).then fun _ _ => rfl
    · exact fun _ => rfl
  | test st d seed =>
    refine .over ?_ fun _ => ⟨trivial, h'⟩
    unfold State.test; split_ifs; exacts [trivial, .over (does_read ..) fun _ => trivial]
  | fix a B =>
    simp only [imitating]
    cases a.handle
    exacts [⟨trivial, h'⟩, .over (does_lot ..) fun _ => ⟨trivial, h'⟩]
  | opens a W m =>
    simp only [imitating]
    cases a.handle
    · exact ⟨trivial, h'⟩
    refine Does.then ?_ fun u => (does_opening ..).mono fun r e => ⟨trivial, (h'.note (.w W.toFixed a.i) a u nofun).same e⟩
    unfold Late.moment; dsimp only
    by_cases u : s.Last R (Input.w W.toFixed a.i) a.party
    · rw [if_pos u]
      refine (does_looks ..).then fun _ => (Does.ask (x := Sum.inl (Ask.sum (.moment _) _ _)) fun m' e => ?_).then fun _ => trivial
      obtain rfl : m = m' := Option.some.inj (Option.ite_none_right_eq_some.1 e).2
      exact ⟨a, W, List.mem_cons_self .., rfl⟩
    · rw [if_neg u]; exact .sample _
  | tell a W r o =>
    refine .over ?_ fun u => ⟨trivial, h'.note _ a u nofun⟩
    split_ifs
    exacts [.over (.ask (x := Sum.inl (Ask.sum (.tell _) _ _)) trivial) fun _ => trivial, .sample _]
  | close a W r o ls l' =>
    have mine : Sent (Op.close a W r o ls l' :: l) W r ls a.i a.party := ⟨a, o, l', List.mem_cons_self .., rfl, rfl⟩
    refine .over ?_ fun u => ⟨trivial, h'.note _ a u fun _ _ _ _ _ _ e => by cases e; exact mine⟩
    by_cases last : s.Last R (a.onLock (Held.added T s.e) W r o ls l') a.party
    · rw [if_pos last]
      refine .over (.ask (x := Sum.inl (Ask.sum (.close _ _) _ _)) ⟨W, r, ls, rfl, ⟨_, mine⟩, fun k hk => ?_⟩) fun _ => trivial
      by_cases e : k = a.party
      exacts [e ▸ mine, h' _ _ _ _ _ _ _ (last k (mem_erase.2 ⟨e, hk⟩))]
    · rw [if_neg last]; exact .sample _
  | respond a W r o ls y =>
    refine Does.then (.ite (fun _ => .ask (x := Sum.inl (Ask.sum (.verdict ..) _ _)) trivial) fun _ =>
      .over (.ask (x := Sum.inl (Ask.token ..)) trivial) fun _ => trivial) fun ok => .ite (fun _ => ?_) fun _ => ⟨trivial, h'⟩
    refine .over ?_ fun u => ⟨trivial, h'.note _ a u fun _ _ _ _ _ _ e => by unfold At.onZ at e; split_ifs at e⟩
    exact .ite (fun _ => .over (.ask (x := Sum.inl (Ask.sum (.respond _) _ _)) trivial) fun _ => trivial) fun _ => .sample _
variable (R N)
theorem quiet_handed {B : Table E × (Graupel.Party → S.Share) → Prog (Op C S) Op.Reply (Output × List (Graupel.Party × Content S))}
    (i : Given S) (h : ∀ A a a', Stays (exactOp g pk) (listed _) (SparedOp R N g pk) (B (⟨i.1, A, a, a'⟩, i.2)) []) :
    Stays (exactAsk g pk) (listed _) (fun o l => SparedSum g pk o fun x => ∃ r n, Ask.sum x r n ∈ l)
      ((toHanded R N C Output).run B i) [] := by
  have ora (z : Sign.Top) : Lowered (C := C) (g := g) (pk := pk) (Caused R N ([] : List (Op C S))) (fun _ => True)
    (call (Sum.inl (Ask.sum (S := S) (.ora z) 0 0))) := .ask trivial
  refine Stays.lift (toHanded R N C Output) (fun l s => Signed l s.2) (fun l _ => Caused R N l) (c₀ := Caused R N [])
    ((ora _).then fun A => (ora _).then fun a => (ora _).then fun a' => ⟨h A a a', nofun, fun _ => id⟩)
    (fun x l s j => ⟨_, .map (does_imitating s.1 x j) fun r u => ⟨u.1, u.2, fun z hz => hz.elim (·.more x) id⟩⟩)
    fun o l s u j => ⟨_, rfl, fun l' hl f hf x m v ⟨_, _, p⟩ e ⟨_, _, q⟩ => ?_⟩
  obtain ⟨a, W, op, τ⟩ := hl _ p m e
  obtain ⟨W', r, ls, rid, one, all⟩ := hl _ q
  rw [τ] at rid one all
  exact u f hf a W m op W' r ls rid.symm one all
end Graupel.Proof.Two.Whole.Wide.Tokens
