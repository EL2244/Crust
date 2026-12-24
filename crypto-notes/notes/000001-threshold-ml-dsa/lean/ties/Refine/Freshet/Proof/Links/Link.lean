import Refine.Freshet.Proof.Links.Seal
/-! # One link under a secret that lies outside -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
variable [Lock] {Y : Setting} {Q σ α : Type} {R : Q → Type} (E : Env Q R) (B : User Y Q R Unit)

variable (b : Bool) (j : ℕ) (i : Party Y) (s : Dig)
def plant : ℕ → Bytes → Prog Q R (Val Y) := fun c _ => (fun y => if c = j ∧ b ∧ i ∉ Y.C then (y.1, update y.2 i s) else y) <$> sample (unif _)
theorem watch_len (get : ℕ → Bytes → Prog Q R (Val Y)) (x : Q ⊕ Call Y) (w : Watched Y) :
    Leaves (fun r => w.1.2.length ≤ r.2.1.2.length ∧ r.2.1.2.length ≤ w.1.2.length + (Call.draws x).toNat) (onto (watch get) x w) := by
  rcases x with z | x; exacts [leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩, lf (drawn_len (.inr x) w.1)]
theorem watch_congr {get get' : ℕ → Bytes → Prog Q R (Val Y)} (x : Q ⊕ Call Y) (w : Watched Y) (h : Call.draws x = true → get w.1.2.length = get' w.1.2.length) :
    onto (watch get) x w = onto (watch get') x w := by
  rcases x with z | x; exacts [rfl, congrArg (_ <$> ·) (drawn_congr (.inr x) w.1 h)]
theorem planted (A : Watched Y → Prop) : seen E B ideal A ≤ mean (unif Dig) fun s => seen E B (plant b j i s) A := by
  have off (s c) (h : c ≠ j) : plant (R := R) b j i s c = ideal c := funext fun _ => by simp only [plant, h, false_and, if_false]; exact id_map _
  have law (F : Val Y → ℝ≥0∞) : mean (unif _) F = mean (unif Dig) fun s => mean (unif _) fun y => F (if b ∧ i ∉ Y.C then (y.1, update y.2 i s) else y) := by
    split
    · rw [mean_comm, mean_unif_prod, mean_unif_prod]
      exact congrArg (mean _) (funext fun o => (Hid.mean_update i fun f => F (o, f)).symm)
    · exact (mean_const ..).symm
  simp only [seen]
  rw [mean_comm]
  refine mean_mono _ fun e _ => ends_early (Pre := fun s t => s = t ∧ s.1.2.length ≤ j) (Post := fun _ s t => s = t ∧ j < s.1.2.length) (Won := fun _ _ => False)
    (fun _ _ _ => False.elim) (fun _ _ => False.elim) ?_ (fun _ _ _ e => e.1 ▸ id) ?_ (fun _ _ e c _ => e.1 ▸ c) B ⟨rfl, Nat.zero_le _⟩ e
  · rintro d x u _ ⟨rfl, lt⟩
    rw [watch_congr (get := plant b j i d) x u fun _ => off _ _ lt.ne']
    exact (Sim.self (watch_len ideal x u)).mono fun r _ ⟨e, c⟩ => e ▸ .inr ⟨rfl, rfl, lt.trans_le c.1⟩
  · rintro x u _ ⟨rfl, le⟩
    by_cases c : Call.draws x = true ∧ u.1.2.length = j
    swap
    · refine .inl ⟨_, fun d => watch_congr x u fun o => off _ _ fun d => c ⟨o, d⟩, (Sim.self (watch_len ideal x u)).mono fun r _ ⟨e, d⟩ => e ▸ ⟨rfl, rfl, ?_⟩⟩
      have := d.2
      cases o : Call.draws x <;> simp only [o, Bool.toNat_false, Bool.toNat_true, true_and] at this c <;> omega
    obtain ⟨⟨v, L⟩, G⟩ := u
    obtain ⟨o, rfl⟩ := c
    rcases x with z | x
    · cases o
    cases x <;> try cases o
    · refine .inr ?_
      simp only [onto, watch, drawn, plant, ideal, Functor.map_map, true_and]
      exact Sim.split law fun _ _ => .inr ⟨rfl, rfl, by simp⟩
    · simp only [onto, watch, drawn, plant, ideal, true_and]
      split
      · exact .inl ⟨_, fun _ => rfl, Sim.pure ⟨rfl, rfl, le_rfl⟩⟩
      · simp only [Functor.map_map]; exact .inr (Sim.split law fun _ _ => .inr ⟨rfl, rfl, by simp⟩)

abbrev Player (Y : Setting) := (Drawing Y × Prop) × Tags
def keyAt : Bytes := if b then Y.O.kemKey (.ofFn s) else []
/-- Ciphertext and secret of the link on the coins c. -/
def boxAt (c : Key) : Option (Bytes × Bytes) := if b then Y.O.encaps (keyAt (Y := Y) b s) (.ofFn c) else some ([], .ofFn c)
def player (c : Key) (x : Q ⊕ Call Y) (t : Player Y) : Prog Q R (Two R Call.Reply x × Player Y) := let z := boxAt (Y := Y) b s c
  (fun r => (r.1.1, r.1.2, r.2)) <$> (beside (linking b j i (keyAt (Y := Y) b s) (z.map (·.1))) x t.1).serve (tags Y.O (.ofFn (fix 32 (z.elim [] (·.2))))) t.2
def Wins (c : Key) (t : Player Y) : Prop := t.2.won ∨ b ∧ ∃ z ∈ boxAt (Y := Y) b s c, Y.O.decaps (.ofFn s) z.1 ≠ z.2
structure Near (w : Watched Y) (t : Player Y) : Prop where
  (sees : Sees w) (log : t.1.1.2 = w.1.2) (onces : t.1.1.1.onces = w.1.1.onces) (tried : t.2.tried = w.1.1.tried)
  (seeds : ∀ κ l, (t.1.1.1.seeds κ l).isSome = (w.1.1.seeds κ l).isSome ∧ ∀ d, ¬ (b ∧ spot b j i w.1.2 = some (κ, d, l)) →
    (t.1.1.1.seeds κ l).map (· d) = (w.1.1.seeds κ l).map (· d))
  (slot : b → i ∉ Y.C → ∀ e ∈ spot b j i w.1.2, (w.1.1.seeds e.1 e.2.2).map (· i) = some (.ofFn s))
  (sent : ∀ κ l, (t.1.1.1.sent κ l).isSome = (w.1.1.sent κ l).isSome) (key : ∀ e, ¬ (t.1.2 ∧ spot b j i w.1.2 = some e) → t.1.1.1.key e = w.1.1.key e)
def Ahead (w : Watched Y) (t : Player Y) : Prop := Near b j i s w t ∧ ¬ t.1.2 ∧ t.2.names = none ∧ t.2.tagged = [] ∧
  ∀ e ∈ spot b j i w.1.2, e.2.2 ∉ Y.C → (w.1.1.sent e.1 e.2.1).isSome → ¬ (w.2.wrapped e ↔ b)
def Behind (c : Key) (w : Watched Y) (t : Player Y) : Prop := Near b j i s w t ∧ t.1.2 ∧ ∃ e ∈ spot b j i w.1.2, e.2.2 ∉ Y.C ∧ ∃ y ∈ w.1.1.sent e.1 e.2.1,
  y.2 e.2.2 = (boxAt (Y := Y) b s c).map (·.2) ∧ t.2.names = (boxAt (Y := Y) b s c).map (fun _ => (y.1, e.2.1.val + 1, e.2.2.val + 1)) ∧
    (∀ u ∈ t.2.tagged, (e, u) ∈ w.1.1.tagged) ∧ ¬ (w.2.fake e ∨ w.2.fail e ∨ Hit w.1.1 e)
variable {b j i s}
theorem spot_snoc {L : List (Place Y)} (a) (h : L.length ≠ j) : spot b j i (L ++ [a]) = spot b j i L := by
  have : (L ++ [a])[j]? = L[j]? := by
    rw [List.getElem?_append]
    split
    · rfl
    · rw [List.getElem?_eq_none (l := L) (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [spot, spot, this]
theorem spot_here {L : List (Place Y)} (a) : spot b L.length i L = none ∧ spot b L.length i (L ++ [a]) = a.getRight?.map fun e => if b then (e.1, i, e.2) else (e.1, e.2, i) := by
  simp [spot]
theorem wraps_near {w t} (h : Near b j i s w t) (κ l aim c m) (n : ¬ (b ∧ spot b j i w.1.2 = some (κ, l, m)) ∨ m ∈ Y.C ∨ ¬ ((aim m).isSome ∧ (w.1.1.seeds κ m).isSome)) :
    t.1.1.1.wraps κ l aim c m = w.1.1.wraps κ l aim c m := by
  have e (v : Vault Y) : (v.seeds κ m).map (Y.O.kemKey <| · l) = ((v.seeds κ m).map (· l)).map Y.O.kemKey := by rw [Option.map_map]; rfl
  unfold Vault.wraps
  rcases n with n | n | n
  · rw [e, e, (h.seeds κ m).2 l n]
  · simp only [if_pos n]
  · have := (h.seeds κ m).1
    cases a : aim m <;> cases a' : w.1.1.seeds κ m <;> simp_all
theorem key_sends {v : Vault Y} {κ l sid aim y} (e : At Y) : (v.sends κ l sid aim y).key e = if (e.1, e.2.1) = (κ, l) then
    if e.2.2 ∈ Y.C then none else (y e.2.2).map fun z => link Y.O sid (l + 1) (e.2.2 + 1) z.2 else v.key e := by
  split
  · rename_i c; cases c; simp only [Vault.key, Vault.sends, Frame.update_at, Option.bind_some, Option.map_map]; rfl
  · rw [Vault.key, sends_away ‹_›]; rfl
/-- What both phases keep in a call that the reduction answers itself. -/
def Holds' (b : Bool) (j : ℕ) (i : Party Y) (w w' : Watched Y) : Prop := (∀ e ∈ spot b j i w.1.2, spot b j i w'.1.2 = some e) ∧
  (∀ e ∈ spot b j i w'.1.2, e.2.2 ∉ Y.C → (w'.1.1.sent e.1 e.2.1).isSome → (w'.2.wrapped e ↔ b) → e ∈ spot b j i w.1.2 ∧ (w.1.1.sent e.1 e.2.1).isSome ∧ (w.2.wrapped e ↔ b)) ∧
  w.1.1.tagged ⊆ w'.1.1.tagged ∧ ∀ e, ∀ y ∈ w.1.1.sent e.1 e.2.1, y ∈ w'.1.1.sent e.1 e.2.1 ∧ (w'.2.fail e → w.2.fail e)
/-- The call does not go to the game on one link. -/
def Own (b : Bool) (j : ℕ) (i : Party Y) (w : Watched Y) (p : Prop) : Call Y → Prop
  | .send κ l _ aim => ∀ m, ¬ (spot b j i w.1.2 = some (κ, l, m) ∧ m ∉ Y.C ∧ (b ↔ (aim m).isSome ∧ (w.1.1.seeds κ m).isSome) ∧ ¬ Refused w.1.1 κ l)
  | .tag e .. | .test e .. => ¬ (p ∧ spot b j i w.1.2 = some e)
  | .guess _ => False
  | _ => True
theorem spot_at {L : List (Place Y)} {κ l m} (h : spot b j i L = some (κ, l, m)) : m = if b then ((spot b j i L).map (·.2.2)).getD i else i := by
  split
  · rw [h]; rfl
  · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h
    rw [if_neg ‹_›] at e; cases e; rfl
theorem own_step {x w t} (h : Near b j i s w t) (o : Own b j i w t.1.2 x) : ∃ q, (∀ c, player (R := R) b j i s c (.inr x) t = q) ∧
    Sim (fun r r' => r.1 = r'.1 ∧ Near b j i s r.2 r'.2 ∧ r'.2.1.2 = t.1.2 ∧ r'.2.2 = t.2 ∧ Holds' b j i w r.2 ∧ r.2.1.1.tried = w.1.1.tried ∧
      ∀ e ∈ spot b j i w.1.2, t.1.2 → r.2.2.fake e → w.2.fake e) (watch (plant b j i s) x w) q := by
  have sees := Sim.self (sees_step (get := plant (R := R) b j i s) (.inr x) w h.sees)
  suffices H : ∃ q, (∀ c, player (R := R) b j i s c (.inr x) t = q) ∧ Sim (fun r r' => Sees r.2 → r.1 = r'.1 ∧ Near b j i s r.2 r'.2 ∧ r'.2.1.2 = t.1.2 ∧ r'.2.2 = t.2 ∧
      Holds' b j i w r.2 ∧ r.2.1.1.tried = w.1.1.tried ∧ ∀ e ∈ spot b j i w.1.2, t.1.2 → r.2.2.fake e → w.2.fake e) (watch (plant b j i s) x w) q from
    H.imp fun q H => ⟨H.1, fun ε g e => (chain' (sees ε g e) (H.2 ε g e)).mono (fun r r' ⟨_, ⟨⟨a, c⟩, d⟩, f⟩ => ⟨a ▸ f.1 (a ▸ c), d.trans f.2⟩) le_rfl le_rfl⟩
  have wr := wraps_near h
  obtain ⟨⟨v, _⟩, G⟩ := w
  obtain ⟨⟨⟨v', L⟩, p⟩, T⟩ := t
  obtain ⟨S, rfl, on', tr, sd, sl, st, ky⟩ := h
  dsimp only at *
  have still : Holds' b j i ((v, L), G) ((v, L), G) := ⟨fun _ => id, fun _ a _ c d => ⟨a, c, d⟩, fun _ => id, fun _ _ a => ⟨a, id⟩⟩
  have plain (x : Call Y) (c) (e : linking (R := R) b j i (keyAt (Y := Y) b s) ((boxAt (Y := Y) b s c).map (·.1)) x ((v', L), p) = (fun r => (r.1, r.2, p)) <$> drawn ideal x (v', L)) :
      player (R := R) b j i s c (.inr x) (((v', L), p), T) = (fun r => (r.1, (r.2, p), T)) <$> drawn ideal x (v', L) := by
    simp only [player, beside, e, serve_map, ideal_serve, Functor.map_map]
  cases x
  · refine ⟨_, fun c => plain _ c rfl, ?_⟩
    simp only [watch, drawn, plant, ideal, Functor.map_map, on']
    refine Sim.both _ fun y S' => ?_
    have e : spot b j i (L ++ [.inl v.onces.length]) = spot b j i L := by
      by_cases c : L.length = j
      · subst c; exact (spot_here _).2.trans (spot_here (.inl 0)).1.symm
      · exact spot_snoc _ c
    have y1 : (if L.length = j ∧ b ∧ i ∉ Y.C then (y.1, update y.2 i s) else y).1 = y.1 := by split <;> rfl
    simp only [y1] at S' ⊢
    exact ⟨trivial, ⟨S', rfl, by simp only [Vault.born, on'], tr, e ▸ sd, e ▸ sl, st, e ▸ ky⟩, trivial, trivial, ⟨fun _ => e ▸ id, e ▸ still.2.1, still.2.2⟩, rfl, fun _ _ _ => id⟩
  · refine ⟨_, fun c => plain _ c rfl, ?_⟩
    simp only [watch, drawn, vault, Functor.map_map, on']
    exact Sim.both _ fun y S' => ⟨rfl, ⟨S', rfl, rfl, tr, sd, sl, st, ky⟩, rfl, rfl, still, rfl, fun _ _ _ => id⟩
  · exact ⟨_, fun c => plain _ c rfl, Sim.pure fun S' => ⟨rfl, ⟨S', rfl, on', tr, sd, sl, st, ky⟩, rfl, rfl, still, rfl, fun _ _ _ => id⟩⟩
  · rename_i κ l rest
    by_cases had : (v.seeds κ l).isSome
    · have had' := (sd κ l).1.trans had
      refine ⟨_, fun c => plain _ c (if_neg fun d => by rw [d.2.2.2] at had'; cases had'), ?_⟩
      simp only [watch, drawn, if_pos had, if_pos had']
      exact Sim.pure fun S' => ⟨rfl, ⟨S', rfl, on', tr, sd, sl, st, ky⟩, rfl, rfl, still, rfl, fun _ _ _ => id⟩
    have had' : ¬ (v'.seeds κ l).isSome := by rwa [(sd κ l).1]
    have fresh (e) (he : e ∈ spot b j i L) (hb : b) : (e.1, e.2.2) ≠ (κ, l) := fun d => by
      obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨u', a, a'⟩ := Option.bind_eq_some_iff.1 a
      rw [if_pos hb] at d
      exact had ((S.placed κ l).2 ⟨j, by rw [a, Sum.getRight?_eq_some_iff.1 a', ← d]⟩)
    have near (f f' : Party Y → Bytes) (ef : ∀ d, ¬ (b ∧ spot b j i (L ++ [.inr (κ, l)]) = some (κ, d, l)) → f' d = f d)
        (e1 : ∀ e ∈ spot b j i L, spot b j i (L ++ [.inr (κ, l)]) = some e) (e2 : ∀ e ∈ spot b j i (L ++ [.inr (κ, l)]), e ∈ spot b j i L ∨
          spot b j i L = none ∧ e = (if b then (κ, i, l) else (κ, l, i)) ∧ (b → i ∉ Y.C → f i = .ofFn s)) (S' : Sees ((v.made κ l f, L ++ [.inr (κ, l)]), G)) :
        Near b j i s ((v.made κ l f, L ++ [.inr (κ, l)]), G) (((v'.made κ l f', L ++ [.inr (κ, l)]), p), T) ∧ p = p ∧ T = T ∧
          Holds' b j i ((v, L), G) ((v.made κ l f, L ++ [.inr (κ, l)]), G) ∧ v.tried = v.tried ∧ ∀ e ∈ spot b j i L, p → G.fake e → G.fake e := by
      refine ⟨⟨S', rfl, on', tr, fun κ' l' => ?_, fun hb hi e he => ?_, st, fun e c => ky e fun d => c ⟨d.1, e1 e d.2⟩⟩, rfl, rfl, ⟨e1, fun e he hc a d => ?_, still.2.2⟩, rfl, fun _ _ _ => id⟩
      · by_cases d : (κ', l') = (κ, l)
        · cases d; simp only [Vault.made, Frame.update_at, Option.isSome_some, Option.map_some, Option.some.injEq, true_and]; exact ef
        · simp only [made_away d]; exact ⟨(sd κ' l').1, fun u c => (sd κ' l').2 u fun a => c ⟨a.1, e1 _ a.2⟩⟩
      · rcases e2 e he with c | ⟨-, rfl, c⟩
        · exact (congrArg _ (made_away (fresh e c hb))).trans (sl hb hi e c)
        · simp only [if_pos hb, Vault.made, Frame.update_at, Option.map_some, c hb hi]
      · rcases e2 e he with c | ⟨-, rfl, -⟩
        · exact ⟨c, a, d⟩
        · cases b
          · exact (had (S.sent κ l a)).elim
          · exact (had ((S.marks _).2.1 (d.2 rfl))).elim
    by_cases c : b ∧ L.length = j ∧ i ∉ Y.C
    · obtain ⟨hb, rfl, hi⟩ := c
      refine ⟨(fun r => (update r.1 i (keyAt (Y := Y) b s), (r.2, p), T)) <$> drawn ideal (.keys κ l rest) (v', L), fun c => ?_, ?_⟩
      · simp only [player, beside, linking, if_pos (show b ∧ L.length = L.length ∧ i ∉ Y.C ∧ v'.seeds κ l = none from ⟨hb, rfl, hi, Option.not_isSome_iff_eq_none.1 had'⟩), true_and]
        rw [serve_map, ideal_serve, Functor.map_map, Functor.map_map]
      simp only [watch, drawn, if_neg had, if_neg had', plant, ideal, Functor.map_map, hb, hi, not_false_eq_true, and_self, if_true]
      subst hb
      refine Sim.both _ fun y S' => ⟨funext fun d => ?_, near _ _ (fun d c => ?_) (fun _ a => by cases (spot_here (.inl 0)).1.symm.trans a)
        (fun e he => .inr ⟨(spot_here (.inl 0)).1, (Option.some.inj ((spot_here _).2.symm.trans he)).symm, fun _ _ => by rw [update_self]⟩) S'⟩
      · dsimp only
        by_cases e : d = i
        · rw [e, update_self, update_self, if_neg hi]; rfl
        · rw [update_of_ne e, update_of_ne e]
      · rw [update_of_ne fun e => c ⟨rfl, by rw [e]; exact (spot_here _).2⟩]
    · refine ⟨_, fun c' => plain _ c' (if_neg fun d => c ⟨d.1, d.2.1, d.2.2.1⟩), ?_⟩
      simp only [watch, drawn, if_neg had, if_neg had', plant, ideal, Functor.map_map, if_neg (show ¬ (L.length = j ∧ b ∧ i ∉ Y.C) from fun d => c ⟨d.2.1, d.1, d.2.2⟩)]
      refine Sim.both _ fun y S' => ⟨rfl, near _ _ (fun _ _ => rfl) ?_ ?_ S'⟩ <;> by_cases e : L.length = j
      · subst e; exact fun _ a => by cases (spot_here (.inl 0)).1.symm.trans a
      · rewrite [spot_snoc _ e]; exact fun _ => id
      · subst e
        exact fun e he => .inr ⟨(spot_here (.inl 0)).1, (Option.some.inj ((spot_here _).2.symm.trans he)).symm, fun hb hi => (c ⟨hb, rfl, hi⟩).elim⟩
      · rw [spot_snoc _ e]; exact fun _ => .inl
  · rename_i κ l sid aim
    have ref : Refused v' κ l ↔ Refused v κ l := by
      simp only [Refused, st, ← Option.not_isSome_iff_eq_none, (sd κ l).1]
    refine ⟨_, fun c => plain _ c (if_neg fun d => o _ ⟨d.1, d.2.1, (sd κ _).1 ▸ d.2.2.1, fun a => d.2.2.2 (ref.2 a)⟩), ?_⟩
    by_cases go : Refused v κ l
    · simp only [watch, drawn, vault, if_pos (show _ ∨ _ ∨ _ from go), if_pos (show _ ∨ _ ∨ _ from ref.2 go), map_pure, Seen.next, if_pos go]
      exact Sim.pure fun S' => ⟨rfl, ⟨S', rfl, on', tr, sd, sl, st, ky⟩, rfl, rfl, still, rfl, fun _ _ _ => id⟩
    have un : v.sent κ l = none := Option.not_isSome_iff_eq_none.1 fun c => go (.inr (.inr c))
    have same (c) : v'.wraps κ l aim c = v.wraps κ l aim c := funext fun m => wr κ l aim c m (by
      by_contra n
      simp only [not_or, not_not] at n
      exact o m ⟨n.1.2, n.2.1, iff_of_true n.1.1 n.2.2, go⟩)
    simp only [watch, drawn, vault, if_neg (show ¬ (_ ∨ _ ∨ _) from go), if_neg (show ¬ (_ ∨ _ ∨ _) from mt ref.1 go), Functor.map_map, Seen.next, if_neg go, same]
    refine Sim.both _ fun c S' => ⟨rfl, ⟨S', rfl, on', tr, sd, sl, fun κ' l' => ?_, fun e a => ?_⟩, rfl, rfl, ⟨fun _ => id, fun e he hc a d => ?_, fun _ => id, fun e y a => ?_⟩, rfl, fun _ _ _ => id⟩
    · by_cases d : (κ', l') = (κ, l)
      · cases d; simp only [Vault.sends, Frame.update_at, Option.isSome_some]
      · simp only [sends_away d, st]
    · simp only [key_sends, ky e a]
    · by_cases f : (e.1, e.2.1) = (κ, l)
      · obtain ⟨κ', l', m⟩ := e
        obtain ⟨rfl, rfl⟩ : κ = κ' ∧ l = l' := by cases f; exact ⟨rfl, rfl⟩
        have nw : ¬ G.wrapped (κ, l, m) := fun a => by have := (S.marks _).1 (.inr a); rw [un] at this; cases this
        exact (o m ⟨he, hc, by simpa [nw] using d.symm, go⟩).elim
      · exact ⟨he, (congrArg _ (sends_away f)).symm.trans a, by simpa [f] using d⟩
    · have f : (e.1, e.2.1) ≠ (κ, l) := fun f => by cases f; cases un.symm.trans a
      exact ⟨(sends_away f).trans a, fun c => c.resolve_right fun c => f c.1⟩
  · rename_i e _ _
    refine ⟨_, fun c => plain _ c (if_neg o), ?_⟩
    simp only [watch, drawn, vault, map_pure, ky e o]
    cases v.key e <;> exact Sim.pure fun S' => ⟨rfl, ⟨S', rfl, on', tr, sd, sl, st, ky⟩, rfl, rfl, ⟨still.1, still.2.1, by simp, still.2.2.2⟩, rfl, fun _ _ _ => id⟩
  · rename_i e _ _ _
    refine ⟨_, fun c => plain _ c (if_neg o), ?_⟩
    simp only [watch, drawn, vault, map_pure, ky e o]
    exact Sim.pure fun S' => ⟨rfl, ⟨S', rfl, on', tr, sd, sl, st, ky⟩, rfl, rfl, still, rfl, fun _ a c d => d.resolve_right fun d => o ⟨c, d.1 ▸ a⟩⟩
  · exact o.elim
theorem wins_stay (c x) (t : Player Y) (h : Wins b s c t) : Leaves (Wins b s c ·.2) (player (R := R) b j i s c x t) := by
  refine h.elim (fun h => lf (leaves_mono (leaves_serve_inv (I := Tags.won) (fun y T a => ?_) _ h) fun _ => .inl)) fun h => leaves_map _ fun _ => .inr h
  rcases y with z | _ | _ | _ | _ <;> simp only [tags]
  · exact leaves_map _ fun _ => a
  · show Tags.won (ite ..); split; exacts [a, .inl a]
  · cases T.names <;> exact a
  all_goals exact .inl a
theorem player_inl (c z) (t : Player Y) : player (R := R) b j i s c (.inl z) t = (·, t) <$> call z := by
  simp only [player, beside, serve_map, serve_call, tags, Functor.map_map]
theorem player_guess (c x) (t : Player Y) : player (R := R) b j i s c (.inr (.guess x)) t = pure ((), (({ t.1.1.1 with
      tried := x :: t.1.1.1.tried, named := t.1.1.1.named ∨ ∃ κ l, ∃ y ∈ t.1.1.1.sent κ l, ∃ m ∉ Y.C, ∃ z ∈ y.2 m, x ∈ hidden Y.O y.1 (l + 1) (m + 1) z }, t.1.1.2), t.1.2),
    { t.2 with tried := x :: t.2.tried, won := t.2.won ∨ ∃ n ∈ t.2.names, x ∈ hidden Y.O n.1 n.2.1 n.2.2 (.ofFn (fix 32 ((boxAt (Y := Y) b s c).elim [] (·.2)))) }) := rfl
theorem box_secret (len : Refine.RangeKeys.Code.Lengths Y.O.toRange) {c z} (h : boxAt (Y := Y) b s c = some z) : List.ofFn (fix 32 z.2) = z.2 := ofFn_fix _ _ (by
  unfold boxAt at h
  split at h
  · exact (len.encaps _ _ z h).2
  · cases h; exact List.length_ofFn)
theorem behind_step (len : Refine.RangeKeys.Code.Lengths Y.O.toRange) (c x) (w : Watched Y) (t : Player Y) (h : Behind b j i s c w t) :
    Sim (fun r r' => Wins b s c r'.2 ∨ r.1 = r'.1 ∧ Behind b j i s c r.2 r'.2) (onto (watch (plant (R := R) b j i s)) x w) (player b j i s c x t) := by
  obtain ⟨N, p, e, he, hc, y, hy, sec, nm, tg, safe⟩ := h
  rcases x with z | x
  · rw [player_inl]; exact Sim.both _ fun _ => .inr ⟨rfl, N, p, e, he, hc, y, hy, sec, nm, tg, safe⟩
  by_cases o : Own b j i w t.1.2 x
  · obtain ⟨q, e', S⟩ := own_step (R := R) N o
    rw [e']
    refine S.mono fun r r' ⟨a1, a2, a3, a4, ⟨k1, _, k3, k4⟩, a6, a7⟩ => .inr ⟨a1, a2, a3 ▸ p, e, k1 e he, hc, y, (k4 e y hy).1, sec, a4 ▸ nm, a4 ▸ fun u hu => k3 (tg u hu), fun d => safe ?_⟩
    refine d.imp (a7 e he p) (Or.imp (k4 e y hy).2 fun ⟨y', a, d⟩ => ⟨y, hy, ?_⟩)
    cases (k4 e y hy).1.symm.trans a
    exact a6 ▸ d
  have S := sees_step (get := plant (R := R) b j i s) (.inr x) w N.sees
  have key : w.1.1.key e = (boxAt (Y := Y) b s c).map fun z => link Y.O y.1 (e.2.1 + 1) (e.2.2 + 1) z.2 := by
    rw [Vault.key, if_neg hc, Option.mem_def.1 hy, Option.bind_some, sec, Option.map_map]; rfl
  have sp : spot b j i t.1.1.2 = some e := N.log ▸ he
  cases x <;> try exact (o trivial).elim
  · refine (o fun m ⟨a, _, _, d⟩ => d (.inr (.inr ?_))).elim
    cases he.symm.trans a; exact Option.isSome_of_mem hy
  · rename_i e' st d
    cases he.symm.trans (not_not.1 o).2
    simp only [player, beside, linking, if_pos (And.intro p sp), serve_map, serve_call, tags, nm, map_pure, onto, watch, drawn_plain (x := .tag e st d) trivial, vault, key] at S ⊢
    cases hz : boxAt (Y := Y) b s c with
    | none => exact Sim.pure (.inr ⟨rfl, N, p, e, he, hc, y, hy, sec, nm, tg, safe⟩)
    | some z =>
      rw [hz] at S
      simp only [Option.map_some, Option.elim_some, box_secret len hz]
      exact Sim.pure (.inr ⟨rfl, { N with sees := S }, p, e, he, hc, y, hy, sec, by rw [hz]; rfl, fun u hu => (List.mem_cons.1 hu).elim (· ▸ List.mem_cons_self)
        fun hu => List.mem_cons_of_mem _ (tg u hu), safe⟩)
  · rename_i e' st d x
    cases he.symm.trans (not_not.1 o).2
    have ok : (∃ n ∈ t.2.names, x = tagOf Y.O st (link Y.O n.1 n.2.1 n.2.2 (.ofFn (fix 32 ((boxAt (Y := Y) b s c).elim [] (·.2))))) d) =
        ∃ k ∈ w.1.1.key e, x = tagOf Y.O st k d := by
      rw [nm, key]
      cases hz : boxAt (Y := Y) b s c with
      | none => simp
      | some z => simp only [Option.map_some, Option.elim_some, box_secret len hz, Option.mem_def, Option.some.injEq, exists_eq_left']
    simp only [player, beside, linking, if_pos (And.intro p sp), serve_map, serve_call, tags, ok, map_pure, onto, watch, drawn_plain (x := .test e st d x) trivial, vault] at S ⊢
    refine Sim.pure (Classical.or_iff_not_imp_left.2 fun n => ⟨rfl, { N with sees := S }, p, e, he, hc, y, hy, sec, nm, tg, fun a => safe (a.imp_left fun a => a.resolve_right fun a => ?_)⟩)
    exact n (.inl (.inr ⟨a.2.1, fun u => a.2.2 (tg _ u)⟩))
  · rename_i x
    rw [player_guess]
    refine Sim.pure (Classical.or_iff_not_imp_left.2 fun n => ⟨rfl, { N with sees := S, tried := congrArg _ N.tried }, p, e, he, hc, y, hy, sec, nm, tg,
      fun a => safe (a.imp_right (Or.imp_right fun ⟨y', a, z, hz, u, hu, d⟩ => ⟨y', a, z, hz, u, (List.mem_cons.1 hu).resolve_left fun f => ?_, d⟩))⟩)
    cases hy.symm.trans a
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 (sec.symm.trans hz)
    exact n (.inl (.inr ⟨_, by rw [nm, hz']; rfl, by rw [hz', Option.elim_some, box_secret len hz']; exact f ▸ d⟩))
theorem ahead_step (len : Refine.RangeKeys.Code.Lengths Y.O.toRange) (x) (w : Watched Y) (t : Player Y) (h : Ahead b j i s w t) :
    (∃ q, (∀ c, player (R := R) b j i s c x t = q) ∧ Sim (fun r r' => r.1 = r'.1 ∧ Ahead b j i s r.2 r'.2) (onto (watch (plant b j i s)) x w) q) ∨
    Sim (fun r (u : Key × _ × Player Y) => Wins b s u.1 u.2.2 ∨ r.1 = u.2.1 ∧ Behind b j i s u.1 r.2 u.2.2) (onto (watch (plant (R := R) b j i s)) x w)
      (sample (unif Key) >>= fun c => (c, ·) <$> player b j i s c x t) := by
  obtain ⟨N, p, nm, tg, off⟩ := h
  rcases x with z | x
  · exact .inl ⟨_, fun _ => player_inl .., Sim.both _ fun _ => ⟨rfl, N, p, nm, tg, off⟩⟩
  by_cases o : Own b j i w t.1.2 x
  · exact .inl ((own_step (R := R) N o).imp fun q H => ⟨H.1, H.2.mono fun r r' ⟨a1, a2, a3, a4, ⟨_, k2, _⟩, _⟩ => ⟨a1, a2, a3 ▸ p, a4 ▸ nm, a4 ▸ tg, fun e he hc a d =>
      let ⟨u1, u2, u3⟩ := k2 e he hc a d; off e u1 hc u2 u3⟩⟩)
  have S := sees_step (get := plant (R := R) b j i s) (.inr x) w N.sees
  cases x <;> try first | exact (o trivial).elim | exact (o fun c => p c.1).elim
  swap
  · refine .inl ⟨_, fun c => by rw [player_guess, nm]; simp only [Option.not_mem_none, false_and, exists_false]; rfl, ?_⟩
    exact Sim.pure ⟨rfl, { N with sees := S, tried := congrArg _ N.tried }, p, nm, tg, off⟩
  rename_i κ l sid aim
  obtain ⟨m, sp, hm, mode, go⟩ : ∃ m, _ := by simpa only [Own, not_forall, not_not] using o
  have ref : ¬ Refused t.1.1.1 κ l := by simpa only [Refused, N.sent, ← Option.not_isSome_iff_eq_none, (N.seeds κ l).1] using go
  have un : w.1.1.sent κ l = none := Option.not_isSome_iff_eq_none.1 fun c => go (.inr (.inr c))
  have wr (c k) : w.1.1.wraps κ l aim (update c m k) = update (t.1.1.1.wraps κ l aim c) m (boxAt (Y := Y) b s k) := funext fun d => by
    by_cases e : d = m
    · subst e
      rw [update_self, Vault.wraps, update_self, boxAt, keyAt]
      cases b
      · have := mt mode.2 nofun
        revert this
        cases aim d <;> cases w.1.1.seeds κ d <;> simp [hm]
      · obtain ⟨a, a'⟩ := mode.1 rfl
        have li : l = i := by obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 sp; cases e; rfl
        have := N.slot rfl (fun c => go (.inl (li ▸ c))) _ sp
        obtain ⟨ek, a⟩ := Option.isSome_iff_exists.1 a
        obtain ⟨sd, a'⟩ := Option.isSome_iff_exists.1 a'
        replace this := (congrArg (Option.map (· i)) a').symm.trans this
        simp only [a, a', Option.bind_some, if_neg hm, Option.map_some, Option.elim_some, if_true, li, show sd i = _ from Option.some.inj this]
    · rw [update_of_ne e, wraps_near N κ l aim c d (.inl fun a => e (by cases sp.symm.trans a.2; rfl)), Vault.wraps, Vault.wraps, update_of_ne e]
  refine .inr ?_
  have sp' : spot b j i t.1.1.2 = some (κ, l, m) := N.log ▸ sp
  have run (k) : (k, ·) <$> player (R := R) b j i s k (.inr (.send κ l sid aim)) t = (fun c => let z := boxAt (Y := Y) b s k; let y := t.1.1.1.wraps κ l aim c
      (k, update (fun m => (y m).map fun z => (z.1, if m ∈ Y.C then z.2 else [])) m ((z.map (·.1)).map (·, [])), ((t.1.1.1.sends κ l sid aim y, t.1.1.2), True),
        if z.isSome then { t.2 with names := some (sid, l + 1, m + 1), won := t.2.won ∨ ∃ x ∈ t.2.tried, x ∈ hidden Y.O sid (l + 1) (m + 1) (.ofFn (fix 32 (z.elim [] (·.2)))) }
        else t.2)) <$> sample (unif _) := by
    simp only [player, beside, linking, ← spot_at sp', if_pos (show _ ∧ _ ∧ _ ∧ ¬ (_ ∨ _ ∨ _) from ⟨sp', hm, (N.seeds κ m).1 ▸ mode, ref⟩), drawn_plain (x := .send κ l sid aim) trivial,
      vault, if_neg (show ¬ (_ ∨ _ ∨ _) from ref), Option.isSome_map]
    split
    · simp only [serve_seq, serve_call, tags, nm, ← spot_at sp']; rfl
    · rfl
  simp only [run, onto, watch, drawn_plain (x := .send κ l sid aim) trivial, vault, if_neg (show ¬ (_ ∨ _ ∨ _) from go), Functor.map_map, Seen.next, if_neg go] at S ⊢
  refine Sim.split (φ := fun k c => update c m k) (fun F => by rw [mean_comm, Hid.mean_update]) fun k c => Classical.or_iff_not_imp_left.2 fun n => ?_
  replace S : Sees (_, _) := S (update c m k)
  simp only [wr] at S ⊢
  have own : (w.1.1.sends κ l sid aim (update (t.1.1.1.wraps κ l aim c) m (boxAt (Y := Y) b s k))).sent κ l = _ := Frame.update_at ..
  refine ⟨funext fun d => ?_, ⟨S, N.log, N.onces, by split <;> exact N.tried, N.seeds, N.slot, fun κ' l' => ?_, fun e a => ?_⟩, trivial, _, sp, hm, _, own, by simp only [update_self],
    by cases boxAt (Y := Y) b s k; exacts [nm, rfl], fun u hu => ?_, ?_⟩
  · by_cases e : d = m
    · subst e; simp only [update_self, if_neg hm, Option.map_map]; rfl
    · simp only [update_of_ne e]
  · by_cases d : (κ', l') = (κ, l)
    · cases d; simp only [Vault.sends, Frame.update_at, Option.isSome_some]
    · simp only [sends_away d, N.sent]
  · simp only [key_sends, N.key e fun c => p c.1]
    refine ite_congr rfl (fun d => ?_) fun _ => rfl
    rw [update_of_ne fun f => a ⟨trivial, sp.trans (congrArg some (by obtain ⟨_, _, _⟩ := e; cases d; cases f; rfl))⟩]
  · split at hu <;> (rw [tg] at hu; cases hu)
  have none (c : w.2.fake (κ, l, m) ∨ w.2.wrapped (κ, l, m)) : False := by have := (N.sees.marks _).1 c; rw [un] at this; cases this
  rintro (a | (a | ⟨-, a, sd, hs, ct, hct, _, hy, z, hz, f⟩) | ⟨_, hy, z, hz, x, hx, f⟩)
  · exact none (.inl a)
  · exact none (.inr ((N.sees.marks _).2.2 a))
  · cases own.symm.trans hy
    have hb : b := mode.2 ⟨a, Option.isSome_of_mem hs⟩
    have li : l = i := by obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 sp; rw [if_pos hb] at e; cases e; rfl
    have := N.slot hb (fun c => go (.inl (li ▸ c))) _ sp
    rw [Option.mem_def.1 hs] at this
    simp only [update_self] at hz hct
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [hz'] at hct; cases hct
    exact n (.inr ⟨hb, z', hz', by rw [← Option.some.inj this, ← li]; exact f⟩)
  · cases own.symm.trans hy
    simp only [update_self] at hz
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hz
    refine n (.inl ?_)
    simp only [hz', Option.isSome_some, if_true, Option.elim_some, box_secret len hz']
    exact .inr ⟨x, N.tried ▸ hx, f⟩
/-- The chance that the game on one link is won under the secret of the box. -/
def boxed (b : Bool) (j : ℕ) (i : Party Y) (s : Dig) (c : Key) : ℝ≥0∞ := let z := boxAt (Y := Y) b s c
  E.law ((linked B b j i (keyAt (Y := Y) b s) (z.map (·.1))).wins Y.O (fix 32 (z.elim [] (·.2)))) True
theorem link_le (len : Refine.RangeKeys.Code.Lengths Y.O.toRange) : seen E B ideal (Linked' b j i) ≤ mean (unif Dig) fun s => mean (unif Key) fun c =>
    boxed E B b j i s c + ind (b ∧ ∃ z ∈ boxAt (Y := Y) b s c, Y.O.decaps (.ofFn s) z.1 ≠ z.2) := by
  refine (planted E B b j i _).trans (mean_mono _ fun s _ => le_trans (mean_mono _ fun e _ => ends_early (μ := unif Key) (h' := player b j i s) (Pre := Ahead b j i s)
    (Post := Behind b j i s) (Won := Wins b s) (A' := Wins b s) wins_stay (fun _ _ => id) (behind_step len) ?_ (ahead_step len) ?_ B (t := (((.start, []), False), ⟨none, [], [], False⟩))
    ⟨⟨sees_start, rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, by simp [spot], fun _ _ => rfl, fun _ _ => rfl⟩, id, rfl, rfl, by simp [spot]⟩ e) ?_)
  · rintro c w t ⟨_, _, e, he, _, _, _, _, _, _, safe⟩ ⟨e', he', -, -, lost⟩
    cases he.symm.trans he'; exact (safe lost).elim
  · rintro w t ⟨N, _, _, _, off⟩ ⟨e, he, mode, hc, lost⟩
    exact (off e he hc (lost.elim (fun c => (N.sees.marks _).1 (.inl c)) fun c => c.elim (fun c => (N.sees.marks _).1 (.inr ((N.sees.marks _).2.2 c)))
      fun ⟨_, a, _⟩ => Option.isSome_of_mem a) mode).elim
  rw [mean_comm]
  refine mean_mono _ fun c _ => ?_
  simp only [boxed, Tagger.wins, linked, discard, Functor.discard, Functor.mapConst, Function.comp, Env.law_true, ← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  rw [mean_lawWith_map]
  erw [serve_map, serve_serve_pair]
  simp only [mean_lawWith_map, ← mean_add_const]
  exact mean_mono _ fun r _ => ind_or_le ..

end Refine.Freshet.Whole.Links
