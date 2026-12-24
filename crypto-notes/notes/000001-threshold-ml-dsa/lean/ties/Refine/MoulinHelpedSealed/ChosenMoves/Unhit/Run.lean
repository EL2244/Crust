import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Witness
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Run
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Whole
/-! # Each machine of the run starts once on each task -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen (seed one plot ageAt pk fixed_through Plot Valued partsB all_rounds lvl lvl_out lvl_next s0 decode_short)
open MoulinHelped.Sealed.OnBytes (Source)
open MoulinHelped.Sessions (types)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros trio_on0)
open Refine.Helped (Tables)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel)
open Three

def drawIn {G : Setup} : Party G × (Command (types G Unit) ⊕ Bid) → Option (Party G × Source)
  | (i, .inr (.open _ task period seed joins ..)) => some (i, drawOf task period seed joins) | _ => none
theorem clean_calling {G : Setup} : ∀ (l : List (Party G × (Command (types G Unit) ⊕ Bid))) (s : Used G), (∀ x ∈ l, ∀ p p', x.2 ≠ .inr (.copy p p')) →
    (l.filterMap drawIn).Nodup → (∀ y ∈ l.filterMap drawIn, y ∉ s) → Clean (calling l) s
  | [], _, _, _, _ => trivial
  | (i, x) :: l, s, c, n, u => by
    have c' := fun y m => c y (List.mem_cons_of_mem _ m)
    rcases x with _ | _ | _ | _ | _
    case inr.open =>
      exact ⟨_, if_neg (u _ (.head _)), fun _ => clean_calling l _ c' (List.nodup_cons.1 n).2 fun y m w =>
        (List.mem_cons.1 w).elim (fun e => (List.nodup_cons.1 n).1 (e ▸ m)) (u y (.tail _ m))⟩
    case inr.copy => exact (c _ (.head _) _ _ rfl).elim
    all_goals exact ⟨s, rfl, fun _ => clean_calling l s c' n u⟩
abbrev first : Source := drawOf (encode Signing.parts) 0 0 none
abbrev second : Source := drawOf (encode partsB) 0 0 none
theorem differ : first ≠ second := by
  have a : decodeParts (encode Signing.parts) = some Signing.parts := decode_short (by rw [Signing.parts_eq]; decide +kernel)
  have b : decodeParts (encode partsB) = some partsB := decode_short (by decide +kernel)
  rw [first, second, drawOf, drawOf, a, b, Signing.parts_eq]; decide +kernel
theorem snoc {l : List (Sit × (Command (types Tri Unit) ⊕ Bid))} {x} (n : (l.filterMap drawIn).Nodup) (h : ∀ y ∈ drawIn x, y ∉ l.filterMap drawIn) :
    ((l ++ [x]).filterMap drawIn).Nodup := by
  rw [List.filterMap_append, List.filterMap_cons]
  cases e : drawIn x
  · simpa using n
  · exact List.nodup_append.2 ⟨n, List.nodup_singleton _, fun a m b w v => h b (List.mem_singleton.1 w ▸ e) (v ▸ m)⟩
theorem longer {β : Type} {l : List β} {n : ℕ} {D : Finset Sit} {j} (h : l.length ≤ n + #D) (hj : j ∉ D) (x) : (l ++ [x]).length ≤ n + #(insert j D) := by
  rw [List.length_append, card_insert_of_notMem hj]; exact Nat.succ_le_succ h
variable {S : Plot} {U : Sequel}
theorem stands_once (ok : S.Ok) {T' : Table Tri} {ι : Type} {o : ι → (z : Making.Octet Tri) → Making.Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T T' ∧ (∀ i, Calm γ S.T i (a i)) ∧ Follows S.key (o m) a) :
    ∃ l : List (Sit × Bid), l.length ≤ 3 * 32 + #(∅ : Finset Sit) ∧ ((∀ x ∈ l, ∃ n < 32, x.2 = bid S n x.1) ∧ ((l.map fun x => (x.1, .inr x.2)).filterMap drawIn).Nodup ∧
      ∀ y ∈ (l.map fun x => (x.1, .inr x.2)).filterMap drawIn, y.2 = first ∧ (32 = 0 → y.1 ∈ (∅ : Finset Sit))) ∧ ∀ m, Signing.Stands S 32 ∅ (Signing.after (o m) l start) :=
  all_rounds (N := 32) (P := fun n D => ∃ l : List (Sit × Bid), l.length ≤ 3 * n + #D ∧ ((∀ x ∈ l, ∃ n < 32, x.2 = bid S n x.1) ∧ ((l.map fun x => (x.1, .inr x.2)).filterMap drawIn).Nodup ∧
      ∀ y ∈ (l.map fun x => (x.1, .inr x.2)).filterMap drawIn, y.2 = first ∧ (n = 0 → y.1 ∈ D)) ∧ ∀ m, Signing.Stands S n D (Signing.after (o m) l start))
    (fun n hn D j hj ⟨l, ln, ⟨s, nd, fs⟩, h⟩ => ⟨l ++ [(j, bid S n j)], longer ln hj _, ⟨fun x u => (List.mem_append.1 u).elim (s x) fun u => ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, by
        have new (y) (e : y ∈ drawIn (G := Tri) (j, .inr (bid S n j))) : n = 0 ∧ y = (j, first) := by
          unfold bid at e; split at e <;> cases e; exact ⟨‹_›, rfl⟩
        rw [List.map_append]
        refine ⟨snoc nd fun y e m => hj (by obtain ⟨z, rfl⟩ := new y e; exact (fs _ m).2 z), fun y m => ?_⟩
        rw [List.filterMap_append] at m
        refine (List.mem_append.1 m).elim (fun m => ⟨(fs y m).1, fun z => mem_insert_of_mem ((fs y m).2 z)⟩) fun m => ?_
        obtain ⟨x, w, e⟩ := List.mem_filterMap.1 m
        cases List.mem_singleton.1 w
        obtain ⟨-, rfl⟩ := new y e
        exact ⟨rfl, fun _ => mem_insert_self ..⟩⟩, fun m => by
      obtain ⟨γ, a, v, q, st⟩ := tb m
      have h := h m
      rw [after_snoc]
      generalize Signing.after (o m) l start = c at h ⊢
      obtain ⟨u, u', e, cl⟩ := st c j (.inr (bid S n j)) h.clear (bid_may ..)
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃, d₄⟩ := steps ok v (q j) hn dk
      rw [order_bid] at e cl
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃ d₄⟩)
    (fun n _ ⟨l, ln, ⟨s, nd, fs⟩, h⟩ => ⟨l, ln, ⟨s, nd, fun y m => ⟨(fs y m).1, nofun⟩⟩, fun m => ⟨(h m).clear, fun j => lvl_next n j ▸ (h m).desk j, (h m).marks,
      fun j => lvl_next n j ▸ (h m).line j, fun ⟨j, v⟩ => (h m).stored ⟨j, lvl_next n j ▸ v⟩⟩⟩)
    ⟨[], le_rfl, ⟨nofun, .nil, nofun⟩, fun _ => stands_start S⟩ 32 le_rfl
theorem runs_once (ok : S.Ok) (ok' : U.Ok S.key S.v) {ι : Type} {o : ι → (z : Making.Octet Tri) → Making.Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T U.T ∧ (∀ i, Calm γ S.T i (a i)) ∧ Follows S.key (o m) a) :
    ∃ l, l.length ≤ 171 ∧ ((∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ (l.filterMap drawIn).Nodup) ∧ ∀ m, Runs S.key S.v U 25 ∅ (told (o m) l start) := by
  obtain ⟨l₀, c₀, ⟨s₀, n₀, f₀⟩, h₀⟩ := stands_once ok tb
  have lv (j) : lvl 32 ∅ j = 32 := lvl_out (notMem_empty j)
  refine (fun ⟨l, ln, ⟨s, nd, _⟩, h⟩ => ⟨l, ln, ⟨s, nd⟩, h⟩) (all_rounds (N := 25) (P := fun n D => ∃ l, l.length ≤ 96 + 3 * n + #D ∧ ((∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧
      (l.filterMap drawIn).Nodup ∧ ∀ y ∈ l.filterMap drawIn, y.2 = second → n = 0 → y.1 ∈ D) ∧ ∀ m, Runs S.key S.v U n D (told (o m) l start))
    (fun n hn D j hj ⟨l, ln, ⟨s, nd, fs⟩, h⟩ => ⟨l ++ [(j, moveAt S.key U n j)], longer ln hj _, ⟨fun x u => (List.mem_append.1 u).elim (s x) fun u => .inr ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, ?_⟩, fun m => ?_⟩)
    (fun n _ ⟨l, ln, ⟨s, nd, _⟩, h⟩ => ⟨l, ln, ⟨s, nd, fun _ _ _ => nofun⟩, fun m => (h m).next⟩)
    ⟨l₀.map fun x => (x.1, .inr x.2), (List.length_map _).trans_le c₀, ⟨fun x u => ?_, n₀, fun y m e => (differ ((f₀ y m).1.symm.trans e)).elim⟩, fun m => ?_⟩ 25 le_rfl)
  · have new (y) (e : y ∈ drawIn (G := Tri) (j, moveAt S.key U n j)) : n = 0 ∧ y = (j, second) := by
      unfold moveAt at e; split_ifs at e <;> cases e; exact ⟨‹_›, rfl⟩
    refine ⟨snoc nd fun y e m => hj (by obtain ⟨z, rfl⟩ := new y e; exact fs _ m rfl z), fun y m w z => ?_⟩
    rw [List.filterMap_append] at m
    refine (List.mem_append.1 m).elim (fun m => mem_insert_of_mem (fs y m w z)) fun m => ?_
    obtain ⟨x, w, e⟩ := List.mem_filterMap.1 m
    cases List.mem_singleton.1 w
    obtain ⟨-, rfl⟩ := new y e
    exact mem_insert_self ..
  · obtain ⟨γ, a, V, q, st⟩ := tb m
    have h := h m
    rw [told_snoc]
    generalize told (o m) l start = c at h ⊢
    obtain ⟨u, u', e, cl⟩ := st c j (moveAt S.key U n j) h.clear (h.may ok.home hj)
    have dk := h.desk j; rw [lvl_out hj] at dk
    obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := Signing.moves ok' ok.home (ok.table ▸ V) (q j) hn dk
    dsimp only
    rw [e]
    exact h.step hj cl d₁ d₂.1 d₂.2 d₃ d₄ d₅
  · obtain ⟨y, w, rfl⟩ := List.mem_map.1 u
    obtain ⟨n, a, b⟩ := s₀ y w
    exact .inl ⟨n, a, congrArg Sum.inr b⟩
  · rw [told_bids]
    have h := h₀ m
    refine runs_start h.clear (fun j => ?_) h.marks (fun j => (h.line j).1) (h.stored ⟨s0, lv _⟩)
    obtain ⟨a, -, b, -, c⟩ := h.desk j
    rw [lv] at c
    exact ⟨a, b, (if_neg (by omega)).mp c⟩
theorem calling_calls {G : Setup} (o : Call G → Bool) : ∀ (l : List (Party G × (Command (types G Unit) ⊕ Bid))) n, l.countP (fun x => o (.step x.1 0 x.2)) ≤ n → Law.Calls o (calling l) n
  | [], _, _ => trivial
  | x :: l, n, h => by
    rw [List.countP_cons] at h
    cases e : o (.step x.1 0 x.2) <;> simp only [e, Bool.false_eq_true, if_true, if_false] at h
    exacts [⟨by rw [e]; exact Nat.zero_le _, fun _ => calling_calls o l _ (by rw [e]; exact h)⟩, ⟨by rw [e]; exact Nat.le_of_add_left_le h, fun _ => calling_calls o l _ (by rw [e]; exact Nat.le_sub_of_add_le h)⟩]
/-- Each start of a key run has a draw of its own, of the first kind. -/
theorem three_starts {l : List (Sit × (Command (types Tri Unit) ⊕ Bid))} (nd : (l.filterMap drawIn).Nodup)
    (h : ∀ x ∈ l, Call.makes (.step x.1 0 x.2) → drawIn x = some (x.1, first)) : l.countP (fun x => Call.makes (.step x.1 0 x.2)) ≤ 3 := by
  have e : (l.filter fun x => Call.makes (.step x.1 0 x.2)).filterMap drawIn = (l.filter fun x => Call.makes (.step x.1 0 x.2)).map fun x => (x.1, first) :=
    (List.filterMap_congr fun x m => h x (List.mem_filter.1 m).1 (List.mem_filter.1 m).2).trans (congrFun List.filterMap_eq_map' _)
  have := nd.sublist (List.filter_sublist.filterMap drawIn (l₁ := l.filter fun x => Call.makes (.step x.1 0 x.2)))
  rw [e, show (fun x : Sit × (Command (types Tri Unit) ⊕ Bid) => (x.1, first)) = (·, first) ∘ Prod.fst from rfl, ← List.map_map] at this
  rw [List.countP_eq_length_filter, ← List.length_map Prod.fst]
  exact (List.Nodup.of_map _ this).length_le_card
theorem signs_clean : SignsClean := fun wide => by
  have wp := wishes; have us := using_holds; have mk := making_holds; have mv := moving_holds
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Sealed.OnBytes.Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T U.T S.key
  obtain ⟨l, ln, ⟨s', nd⟩, h⟩ := runs_once ok ok' (o := tableAt S.g f e) fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tableAt S.g f e 0
  have s (x) (m : x ∈ l) : Short x.2 := (s' x m).elim (fun ⟨n, u, v⟩ => v ▸ bid_short S n x.1 u) fun ⟨n, u, v⟩ => v ▸ move_short wide ok.home u x.1
  replace h := h 0
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₆, e₇⟩ := h.ends ok' ok.home
  have valid (m) : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Box.Ora.a S.key.rho))) m (Sealed.OnBytes.Run.Later.signature S.key)) = .pure True :=
    ok.table ▸ Sealed.OnBytes.Run.Later.valid S.key m
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits Tri (tablesAt o).K := ⟨Keys.tri_laid, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  obtain ⟨At, Mv, l₁, l₂, hp⟩ := parts_at us mk mv hT (spareAt o) seed 0 0
  obtain ⟨w, mw, rel⟩ := follows_told wp l₁ l₂ (fun i n k m => (hp i n k m).1) (fun i n k m => (hp i n k m).2) l s
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun t => t.elim e₄ e₀
  have lg : w.log = viewed (told (tableAt S.g f e 0) l start) := rel.log
  refine ⟨Tri, tablesAt o, l, S.key, [], one, Sealed.OnBytes.Run.Later.signature S.key, seed, 0, clean_calling l [] (fun x m p p' e => ?_) nd nofun,
    ⟨⟨fun _ => calling_calls _ l _ (List.countP_le_length.trans ln), fun _ => calling_calls _ l _ (three_starts nd fun x m e => ?_)⟩, le_rfl, le_rfl, fun x m p t d u k o o' e => ?_⟩, hT, tri_fits, ok.home ▸ trio_on0, rfl, rfl, rfl, ((), w), mw, rel.sound, lg ▸ e₁, lg ▸ e₂, lg ▸ e₃,
    fun i => ?_, lg ▸ e₅, ?_, valid _, [0], ?_⟩
  · obtain ⟨n, -, v⟩ | ⟨n, -, v⟩ := s' x m <;> rw [v] at e <;> revert e
    · unfold bid; split <;> nofun
    · unfold moveAt; split_ifs <;> nofun
  · obtain ⟨i, x⟩ := x
    obtain ⟨n, -, v⟩ | ⟨n, -, v⟩ := s' _ m <;> dsimp only at v <;> subst v <;> revert e
    · unfold bid; split
      exacts [fun _ => rfl, nofun]
    · unfold moveAt; split_ifs
      · have b : decodeParts (encode partsB) = some partsB := decode_short (by decide +kernel)
        exact fun e => absurd (of_decide_eq_true e) (by show Refine.Helped.part (encode partsB) 1 ∉ _; rw [Refine.Helped.part, b]; decide +kernel)
      all_goals nofun
  · obtain ⟨n, -, v⟩ | ⟨n, -, v⟩ := s' x m <;> rw [v] at e <;> revert e
    · unfold bid; split <;> nofun
    · unfold moveAt; split_ifs <;> nofun
  · obtain ⟨r, e⟩ := (h.desk i).named
    have m := (rel.desks i).shares
    erw [e] at m
    obtain ⟨x, l', u, -, v⟩ := List.forall₂_cons_right_iff.1 m
    exact ⟨x, v ▸ List.mem_cons_self, u.key.symm⟩
  · show Yields S.g w.log _ _ _ _ _
    rw [lg]; exact (congrArg (Yields · _ _ _ _ _ _) ok.table).mpr e₇
  · show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, fixed_through _ S.g _ fun _ => rfl]
    erw [valid [0]]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, ?_⟩)
    show Stored w.log S.key ∧ ¬ Excused w.log S.key [0] ∧ Budget w.log ∧ Capped w.log
    rw [lg]
    exact ⟨e₃, e₆, e₁, e₂⟩
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit
