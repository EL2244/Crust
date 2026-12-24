import MoulinMajority.Model.Bytes.UniformRelay
noncomputable section
namespace MoulinMajority.UniformRelay
open Classical Function Shared.Games Common
open Quantum (Same)
namespace Early

section Generic
variable {M Z α β γ δ : Type} {RM : M → Type} {V : Z → Type}
theorem draw_comm (p : PMF γ) (q : PMF δ) (f : γ → δ → Prog M RM α) :
    Same (.draw p fun a => .draw q fun b => f a b) (.draw q fun b => .draw p fun a => f a b) :=
  fun _ _ _ => PMF.bind_comm ..
theorem ask_comm (x : M) (q : PMF δ) (f : RM x → δ → Prog M RM α) :
    Same (.ask x fun a => .draw q fun b => f a b) (.draw q fun b => .ask x fun a => f a b) :=
  fun _ _ _ => PMF.bind_comm ..
variable (ν : (z : Z) → PMF (V z))
def kept (p : Prog (M ⊕ Z) (Two RM V) α) (T : Tab V) : Prog M RM α := Prod.fst <$> p.serve (keeps ν) T
abbrev low (q : Prog Z V β) : Prog (M ⊕ Z) (Two RM V) β := q.via fun y => .ask (.inr y) .ret
variable {ν}
theorem kept_hit {z : Z} {T : Tab V} {v} (e : T z = some v) (k : V z → Prog (M ⊕ Z) (Two RM V) α) :
    kept ν (.ask (.inr z) k) T = kept ν (k v) T := by
  change Prod.fst <$> (keeps (V := RM) ν (.inr z) T).bind _ = _
  simp only [keeps, e]; rfl
theorem kept_miss {z : Z} {T : Tab V} (e : T z = none) (k : V z → Prog (M ⊕ Z) (Two RM V) α) :
    kept ν (.ask (.inr z) k) T = .draw (ν z) fun v => kept ν (k v) (update T z (some v)) := by
  change Prod.fst <$> (keeps (V := RM) ν (.inr z) T).bind _ = _
  simp only [keeps, e]; rfl
theorem drawn_early (z : Z) (p : Prog (M ⊕ Z) (Two RM V) α) : ∀ T : Tab V, T z = none →
    Same (kept ν p T) (.draw (ν z) fun v => kept ν p (update T z (some v))) := by
  induction p with
  | ret a => exact fun T _ => (Same.drop _ fun _ _ => .refl _).symm
  | draw q k ih => exact fun T e => (Same.draw q fun b _ => ih b T e).trans (draw_comm q (ν z) _)
  | ask c k ih =>
    intro T e
    rcases c with x | c
    · exact (Same.ask x fun r => ih r T e).trans (ask_comm x (ν z) _)
    by_cases u : c = z
    · subst u
      rw [kept_miss e]
      exact .draw _ fun v _ => .of_eq (kept_hit (T := update T c (some v)) (update_self ..) k).symm
    cases w : T c with
    | some y =>
      rw [kept_hit w]
      exact (ih y T e).trans (.draw _ fun v _ => .of_eq (kept_hit ((update_of_ne u ..).trans w) k).symm)
    | none =>
      rw [kept_miss w]
      refine (Same.draw _ fun y _ => ih y _ ((update_of_ne (Ne.symm u) ..).trans e)).trans ((draw_comm (ν c) (ν z) _).trans
        (.draw _ fun v _ => .of_eq ?_))
      rw [kept_miss ((update_of_ne u ..).trans w)]
      exact congrArg _ (funext fun y => by rw [update_comm u])
theorem read_early (z : Z) (p : Prog (M ⊕ Z) (Two RM V) α) (T : Tab V) :
    Same (kept ν p T) (kept ν (.ask (.inr z) fun _ => p) T) := by
  cases e : T z with
  | some v => exact .of_eq (kept_hit e fun _ => p).symm
  | none => rw [kept_miss e]; exact drawn_early z p T e
theorem low_bind (q : Prog Z V γ) (f : γ → Prog Z V β) (F : β → Prog (M ⊕ Z) (Two RM V) α) :
    (low (q.bind f)).bind F = (low q).bind fun a => (low (f a)).bind F :=
  (congrArg (·.bind F) (Hop.via_bind _ q f)).trans (Law.bind_assoc ..)

variable {Z' T : Type} {V' : Z' → Type} (ν) (ν' : (z : Z') → PMF (V' z)) (join : T → Tab V' → Tab V)
def Tw (H : T) (P : Prog (M ⊕ Z) (Two RM V) α) (P' : Prog (M ⊕ Z') (Two RM V') α) : Prop :=
  ∀ U, Same (kept ν P (join H U)) (kept ν' P' U)
variable {ν ν' join}
theorem Tw.served {cell : (c : Z) → T → Prog Z' V' (V c × T)}
    (one : ∀ c H (F : V c → Prog (M ⊕ Z) (Two RM V) α) F', (∀ r : V c × T, Tw ν ν' join r.2 (F r.1) (F' r)) →
      Tw ν ν' join H (.ask (.inr c) F) ((low (cell c H)).bind F'))
    (q : Prog Z V β) {F : β → Prog (M ⊕ Z) (Two RM V) α} {F'} (h : ∀ r : β × T, Tw ν ν' join r.2 (F r.1) (F' r)) :
    ∀ H, Tw ν ν' join H ((low q).bind F) ((low (q.serve cell H)).bind F') := by
  induction q with
  | ret b => exact fun H => h (b, H)
  | draw p k ih => exact fun H U => .draw p fun b _ => ih b H U
  | ask c k ih => intro H; rw [Prog.serve, low_bind]; exact one c H _ _ fun r => ih r.1 r.2
def Only (ok : Z → Prop) : Prog Z V β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only ok (k b) | .ask z k => ok z ∧ ∀ v, Only ok (k v)
theorem Tw.read {read : (c : Z) → Prog Z' V' (V c)} {ok : Z → Prop} {H : T}
    (one : ∀ c (F : V c → Prog (M ⊕ Z) (Two RM V) α) F', ok c → (∀ v, Tw ν ν' join H (F v) (F' v)) →
      Tw ν ν' join H (.ask (.inr c) F) ((low (read c)).bind F'))
    (q : Prog Z V β) (hq : Only ok q) {F : β → Prog (M ⊕ Z) (Two RM V) α} {F'} (h : ∀ b, Tw ν ν' join H (F b) (F' b)) :
    Tw ν ν' join H ((low q).bind F) ((low (q.via read)).bind F') := by
  induction q with
  | ret b => exact h b
  | draw p k ih => exact fun U => .draw p fun b _ => ih b (hq b) U
  | ask c k ih => rw [Prog.via, low_bind]; exact one c _ _ hq.1 fun v => ih v (hq.2 v)
theorem low_map (f : γ → β) (q : Prog Z V γ) (F : β → Prog (M ⊕ Z) (Two RM V) α) :
    (low (f <$> q)).bind F = (low q).bind fun a => F (f a) := low_bind q _ F
theorem Tw.assoc {H : T} {γ' δ' : Type} {p : Prog (M ⊕ Z) (Two RM V) γ} {f : γ → Prog (M ⊕ Z) (Two RM V) δ} {g}
    {p' : Prog (M ⊕ Z') (Two RM V') γ'} {f' : γ' → Prog (M ⊕ Z') (Two RM V') δ'} {g' : δ' → Prog (M ⊕ Z') (Two RM V') α}
    (h : Tw ν ν' join H (p.bind fun a => (f a).bind g) (p'.bind fun a => (f' a).bind g')) :
    Tw ν ν' join H ((p.bind f).bind g) ((p'.bind f').bind g') := by rwa [Law.bind_assoc, Law.bind_assoc]
end Generic

open Moulin.Proof
variable {G : Setup} {M α : Type} {RM : M → Type}
def join (H : DrawnStreams) (U : Tab UniformCell.Ans) : Tab Cell.Ans
  | .pub f => U (.pub f) | .own x => U (.own x) | .dither y r d => H.lookup (y, r, d)
theorem join_pub (H U f v) : update (join H U) (.pub f) (some v) = join H (update U (.pub f) (some v)) := by
  funext c
  by_cases e : c = .pub f
  · subst e; exact (update_self ..).trans (update_self (UniformCell.pub f) (some v) U).symm
  rw [update_of_ne e]
  cases c with
  | pub g => exact (update_of_ne (a := UniformCell.pub g) (fun h => e (by cases h; rfl)) ..).symm
  | own x => exact (update_of_ne (a := UniformCell.own x) (a' := .pub f) (fun h => by cases h) ..).symm
  | dither => rfl
theorem join_own (H U x v) : update (join H U) (.own x) (some v) = join H (update U (.own x) (some v)) := by
  funext c
  by_cases e : c = .own x
  · subst e; exact (update_self ..).trans (update_self (UniformCell.own x) (some v) U).symm
  rw [update_of_ne e]
  cases c with
  | pub g => exact (update_of_ne (a := UniformCell.pub g) (a' := .own x) (fun h => by cases h) ..).symm
  | own y => exact (update_of_ne (a := UniformCell.own y) (fun h => e (by cases h; rfl)) ..).symm
  | dither => rfl
theorem join_dith {H : DrawnStreams} (U) {y r d} (v) (h : H.lookup (y, r, d) = none) :
    update (join H U) (.dither y r d) (some v) = join (H ++ [((y, r, d), v)]) U := by
  funext c
  by_cases e : c = .dither y r d
  · subst e; refine (update_self ..).trans ?_
    simp [join, List.lookup_append, h]
  rw [update_of_ne e]
  cases c with
  | pub g => rfl
  | own x => rfl
  | dither y' r' d' =>
    have : ((y', r', d') == (y, r, d)) = false := beq_false_of_ne fun h => e (by cases h; rfl)
    simp [join, List.lookup_append, List.lookup, this]
abbrev Twins (H : DrawnStreams) (P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (P' : Prog (M ⊕ UniformCell) (Two RM UniformCell.Ans) α) :=
  Tw Cell.law UniformCell.law join H P P'
def Has (H : DrawnStreams) (x : DitherKey) : Prop := (H.lookup x).isSome
theorem tw_streams (x : DitherKey) (H) (F : (Fin 8 → Stream) → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (h : ∀ v H', Has H' x → (∀ y, Has H y → Has H' y) → Twins H' (F v) (F' (v, H'))) :
    Twins H (.ask (.inr (.dither x.1 x.2.1 x.2.2)) F) ((low (streams x H)).bind F') := fun U => by
  cases e : H.lookup x with
  | some v =>
    rw [kept_hit (T := join H U) (z := Cell.dither x.1 x.2.1 x.2.2) e, streams, e]
    exact h v H (by rw [Has, e]; rfl) (fun _ u => u) U
  | none =>
    rw [kept_miss (T := join H U) (z := Cell.dither x.1 x.2.1 x.2.2) e, streams, e]
    refine .draw _ fun v _ => ?_
    rw [join_dith U v e]
    refine h v _ (by simp [Has, List.lookup_append, e]) (fun y u => ?_) U
    obtain ⟨w, u⟩ := Option.isSome_iff_exists.1 u
    simp [Has, List.lookup_append, u]
theorem tw_pub {H f} {F : f.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ v, Twins H (F v) (F' v)) :
    Twins H (.ask (.inr (.pub f)) F) (.ask (.inr (.pub f)) F') := fun U => by
  cases e : U (.pub f) with
  | some v => rw [kept_hit e, kept_hit (T := join H U) (z := Cell.pub f) e]; exact h v U
  | none =>
    rw [kept_miss e, kept_miss (T := join H U) (z := Cell.pub f) e]
    exact .draw _ fun v _ => join_pub H U f v ▸ h v _
theorem tw_own {H x} {F : Stream → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ v, Twins H (F v) (F' v)) :
    Twins H (.ask (.inr (.own x)) F) (.ask (.inr (.own x)) F') := fun U => by
  cases e : U (.own x) with
  | some v => rw [kept_hit e, kept_hit (T := join H U) (z := Cell.own x) e]; exact h v U
  | none =>
    rw [kept_miss e, kept_miss (T := join H U) (z := Cell.own x) e]
    exact .draw _ fun v _ => join_own H U x v ▸ h v _
theorem tw_cell (c : Cell) (H) (F : c.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (h : ∀ r : c.Ans × DrawnStreams, Twins r.2 (F r.1) (F' r)) : Twins H (.ask (.inr c) F) ((low (cell c H)).bind F') := by
  cases c with
  | pub f => exact tw_pub fun v => h (v, H)
  | own x => exact tw_own fun v => h (v, H)
  | dither y r d => exact tw_streams (y, r, d) H F F' fun v H' _ _ => h (v, H')
def Ready (H : DrawnStreams) : Cell → Prop | .dither y r d => Has H (y, r, d) | _ => True
theorem tw_read {H} (c : Cell) (F : c.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F') (ok : Ready H c)
    (h : ∀ v, Twins H (F v) (F' v)) : Twins H (.ask (.inr c) F) ((low (read H c)).bind F') := by
  cases c with
  | pub f => exact tw_pub h
  | own x => exact tw_own h
  | dither y r d =>
    intro U
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 ok
    rw [kept_hit (T := join H U) (z := Cell.dither y r d) e, read, e]
    exact h v U
theorem tw_fill {P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} : ∀ (l : List DitherKey) (H),
    (∀ H', (∀ x ∈ l, Has H' x) → (∀ y, Has H y → Has H' y) → Twins H' P (F' H')) → Twins H P ((low (fill l H)).bind F')
  | [], H, h => h H nofun fun _ u => u
  | x :: l, H, h => fun U => by
    refine (read_early (.dither x.1 x.2.1 x.2.2) P _).trans ?_
    rw [show fill (x :: l) H = (streams x H).bind fun r => fill l r.2 from rfl, low_bind]
    exact tw_streams x H _ _ (fun v H' a b => tw_fill l H' fun H'' a' b' =>
      h H'' (List.forall_mem_cons.2 ⟨b' x a, a'⟩) fun y u => b' y (b y u)) U

def Full (s : HiddenStore G) (H : DrawnStreams) : Prop := ∀ x ∈ due s, Has H x
theorem mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {a : A} {b : B} {l : List (A × B)} (e : l.lookup a = some b) :
    (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
  simp
theorem own_ready {s : HiddenStore G} {H} (h : Full s H) (x : Place) (hx : x.2.1 ∈ s.disclosed.map (·.1)) : Only (Ready H) (s.own x) := by
  unfold HiddenStore.own
  split
  · exact ⟨trivial, fun _ => trivial⟩
  · next y r d j e =>
    exact ⟨h _ (List.mem_filterMap.2 ⟨(x, .dither y r d, j), mem_of_lookup e, if_pos hx⟩), fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
theorem ask_ready {s : HiddenStore G} {H} (h : Full s H) (f : Fun) : Only (Ready H) (s.ask f) := by
  cases f with
  | g w y =>
    dsimp only [HiddenStore.ask]
    split
    · next x e => exact own_ready h _ (List.mem_map_of_mem (List.mem_of_find?_eq_some e))
    · exact ⟨trivial, fun _ => trivial⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
variable (k : Kit G)
theorem tw_answer (x : SecretCall G) {s H} (h : Full s H) (F : x.Reply × HiddenStore G → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (u : ∀ r s H, Full s H → Twins H (F (r, s)) (F' (r, s, H))) :
    Twins H ((low (s.answer k x)).bind F) ((low (answer k x (s, H))).bind F') := by
  by_cases e : ∃ f, x = .ask f
  · obtain ⟨f, rfl⟩ := e
    rw [answer, HiddenStore.answer, low_map, low_map]
    exact Tw.read tw_read _ (ask_ready h f) fun r => u r s H h
  · have e' : answer k x (s, H) = ((s.answer k x).serve cell H).bind fun y =>
        (fill (due y.1.2) y.2).bind fun H' => .ret (y.1.1, y.1.2, H') := by
      cases x <;> first | rfl | exact (e ⟨_, rfl⟩).elim
    rw [e', low_bind]
    refine Tw.served tw_cell _ (fun r => ?_) H
    rw [low_bind]
    exact tw_fill _ _ fun H' a _ => u _ _ H' a
theorem tw_run (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) α) : ∀ s H, Full s H →
    Twins H ((p.serve (MoulinMajority.relay k α).host s).bind fun r => .ret r.1) ((p.serve (relay k α).host (s, H)).bind fun r => .ret r.1) := by
  induction p with
  | ret a => exact fun s H _ U => .refl _
  | draw q f ih => exact fun s H h U => .draw q fun b _ => ih b s H h U
  | ask x f ih =>
    intro s H h
    rcases x with x | x
    · cases x <;> exact fun U => .ask _ fun r => ih r s H h U
    exact Tw.assoc (tw_answer k x h _ _ fun r s H h => ih r s H h)
end Early
open MoulinMajority.UniformRelay.Early Moulin.Proof in
theorem twin : SameLaw := fun G k α B => by
  have e : Early.join [] (fun _ => none) = fun _ => none := funext fun c => by cases c <;> rfl
  refine .draw _ fun x _ => ?_
  have := tw_run k (B fun h => (k.K.gen (x h)).1) { seeds := x } [] nofun fun _ => none
  rw [e] at this
  exact this
end MoulinMajority.UniformRelay
