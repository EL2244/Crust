import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Calls
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Falls
/-! # Part (b) on real messages, the points and the commitment of h: moves, streams, G, looks, seats and the naming -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Wire.Guard (HonestTag minmax_le minmax_not entered entered_field entered_round error_zero)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {n : ℕ} {x x' : Ground Λ U} {z z' : Tables Λ U}

/-! ## One program in both games -/
theorem left_eq (c : Asked Λ T N F) (s : Laid Λ) (x : Ground Λ U) : left h loads U P d b o e y S c (s, x) =
    (lawWith (pieces h U e S) (laid h loads P d b o e y c s) x).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem right_eq (c : Asked Λ T N F) (s : Wire.Desk Λ) (z : Tables Λ U) : right h loads U P d b o e y S c (s, z) =
    (lawWith (sheets U) (middle h loads P d b o e y S c s) z).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem Core.gain (c : Core h P e k B n x z) {A} (q : Quiet P A x x' z z') (hA : ∀ c, A c → ¬ Apart h k c) (hT : ∀ c, A c → ¬ HonestTag k c) :
    Core h P e k B n x' z' := by
  refine ⟨q.gains.below.1, c.fell.trans q.gains.below.2.2.symm, fun u => (q.right u).trans ((c.hashes u).trans (congrFun q.left u).symm),
    q.left ▸ c.size, c.order.gain q.gains.below.2.1, fun m i j u s hi hj w => ?_, q.left ▸ q.gains.vowed ▸ c.prints, c.cells.gain q.gains hA⟩
  by_cases a : A (.inl ((m, min i j, max i j), j, i, .tag u s))
  · exact (hT _ a ⟨minmax_le i j, (minmax_not hi hj).1, (minmax_not hi hj).2⟩).elim
  · exact c.tags m i j u s hi hj (by rwa [(q.gains.off a).1] at w)
variable (h P e) in
/-- The relation on the results of one call. -/
abbrev Kept {α : Type} (n : ℕ) (r : α × Laid Λ × Ground Λ U) (r' : α × Wire.Desk Λ × Tables Λ U) : Prop :=
  r.1 = r'.1 ∧ Tie h P e n r.2 r'.2 ∧ (r'.2.1.named = false → (r'.2.1.seats h).round = 21)
theorem same_tie (keep : Retains U) {α β : Type} {A} {p : Lower Λ T N F α} (w : Within A p) (c : Core h P e k B n x z)
    (waits : k.named = false → (k.seats h).round = 21) (hA : ∀ c, A c → ¬ Apart h k c) (hT : ∀ c, A c → ¬ HonestTag k c) (f : α → β) :
    Exact (Kept h P e n) ((lawWith (pieces h U e S) ((fun u => (f u, B, bare k)) <$> p.via down) x).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (sheets U) ((fun u => (f u, k)) <$> p) z).map fun r => (r.1.1, r.1.2, r.2)) :=
  Coupled.map (map_on ((within_same keep w c.below fun u m => c.cells.same u (hA u m)).imp fun _ _ _ _ q =>
    ⟨congrArg f q.1, ⟨rfl, c.gain q.2 hA hT⟩, waits⟩))
theorem still_tie {α : Type} (u : α) {k' : Wire.Desk Λ} (c : Core h P e k' B n x z) (waits : k'.named = false → (k'.seats h).round = 21) :
    Exact (Kept h P e n) ((lawWith (pieces h U e S) (pure (u, B, bare k')) x).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (sheets U) (pure (u, k')) z).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, ⟨rfl, c⟩, waits⟩

/-! ## Moves of signing, streams, G and looks -/
theorem keeps_move (keep : Retains U) (a : Move (scheme F T N)) : Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.move a)) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  rw [error_zero, left_eq, right_eq]
  have w : Within (fun _ => False) (if Wire.Open Λ T N F k.seats a then lower N (pass T N F a) else pure (refusal T N F a) : Lower Λ T N F _) := by
    split_ifs with op
    · refine ⟨?_, fun _ => trivial⟩
      rcases a with _ | _ | _ | _
      exacts [trivial, trivial, op, trivial]
    · trivial
  have l : laid h loads P d b o e y (.inl (.move a)) (B, bare k) = (fun u => (u, B, bare k)) <$>
      (if Wire.Open Λ T N F k.seats a then lower N (pass T N F a) else pure (refusal T N F a) : Lower Λ T N F _).via down := by
    simp only [laid, owned, acting, via_map, Functor.map_map]; rfl
  rw [l]
  exact same_tie keep w c waits (fun _ => False.elim) (fun _ => False.elim) id
theorem keeps_stream (keep : Retains U) (a : Stream) : Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.stream a)) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  rw [error_zero, left_eq, right_eq]
  have l : laid h loads P d b o e y (.inl (.stream a)) (B, bare k) = (fun u => (u, B, bare k)) <$>
      (lower N (relay T N F P (.inr a)) : Lower Λ T N F _).via down := by
    simp only [laid, owned, acting, via_map, Functor.map_map]
  rw [l]
  exact same_tie keep (within_relay (P := P) (.inr a)) c waits (fun _ => False.elim) (fun _ => False.elim) id
theorem Cells.congr {t X} {t₁ t₂ : Notes Λ} (c : Cells T N h e k t X t₁) (s : ∀ z, t₂ (.inr z) = t₁ (.inr z)) : Cells T N h e k t X t₂ :=
  { c with same := fun z n => (c.same z n).trans (s z).symm, blind := fun j m z u v => (s _).trans (c.blind j m z u v) }
theorem keeps_hash (a : Wire.Spot) : Keeps (Λ := Λ) h loads U P d b o e y S 1 0 (.inl (.hash a)) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  have l : laid h loads P d b o e y (.inl (.hash a)) (B, bare k) = (fun u => (u, B, bare k)) <$>
      call (R := Piece.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (.inr (.inl (.G a))) := rfl
  have r : middle h loads P d b o e y S (.inl (.hash a)) k = (·, k) <$>
      call (R := Two (Deep.Ans (T := T) (N := N) (F := F)) (Note.Ans Λ)) (.inr (.read (.inl a))) := rfl
  rw [left_eq, right_eq, l, r, lawWith_map, lawWith_map, lawWith_call, lawWith_call, PMF.map_comp, PMF.map_comp]
  refine Coupled.map ((hash_same (P := P) (A := fun _ => False) a c.below c.hashes c.prints c.size).mono (fun r r' u => ?_) (by simp) (by simp))
  obtain ⟨q, g, hs, -, -, size, pr⟩ := u
  have cells (w) := g.off (c := w) id
  have ex : r.2.2.2.1 = x.2.2.1 := funext fun w => (cells w).1
  refine ⟨q, ⟨rfl, g.below.1, c.fell.trans g.below.2.2.symm, hs, size, c.order.gain g.below.2.1, ex ▸ c.tags, pr, ?_⟩, waits⟩
  dsimp only [Function.comp]
  rw [ex, g.used]
  exact c.cells.congr fun w => (cells w).2
theorem shown_apart {c : Secret Λ} (s : Wire.Shown k.fallen c) (safe : h ∉ k.fallen) : ¬ Apart h k c := by
  rcases c with c | c
  · exact fun ⟨j, m, q⟩ => q.hidden safe m s
  · rcases c with _ | _ | _ | _ <;> simp only [Apart, Wire.Shown] at s ⊢
    all_goals first | (rintro rfl; exact safe s) | exact id
theorem keeps_look (keep : Retains U) (a : Secret Λ) : Keeps h loads U P d b o e y S 0 0 (.inl (.look a)) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  rw [error_zero, left_eq, right_eq, middle]
  by_cases s : Wire.Shown k.fallen a
  · have l : laid h loads P d b o e y (.inl (.look a)) (B, bare k) = (fun u => (some u, B, bare k)) <$>
        (note (.read (.inr a)) : Lower Λ T N F _).via down := by
      simp only [laid, owned, acting, if_pos (show Wire.Shown (bare k).fallen a from s), via_map, Functor.map_map]
    rw [l, if_pos s]
    exact same_tie keep (A := (· = a)) (p := note (.read (.inr a))) ⟨rfl, fun _ => trivial⟩ c waits (fun _ m => m ▸ shown_apart s c.order.safe)
      (fun _ m => m ▸ Wire.Guard.shown_not_tag s) some
  · have l : laid h loads P d b o e y (.inl (.look a)) (B, bare k) = (pure (none, B, bare k) : Pieces Λ T N F _) := by
      simp only [laid, owned, acting, if_neg (show ¬ Wire.Shown (bare k).fallen a from s)]; rfl
    rw [l, if_neg s]
    exact still_tie _ c waits

/-! ## The rows of the engine -/
theorem Core.enter {mk : Bool} {W : Party → Prop} {H : Party → Keygen.Whole.Held} (c : Core h P e k B n x z)
    (w : ∀ j, W j → (k.seats j).round = 21) : Core h P e (entered k mk W H) B n x z := by
  have none {j} (s : W j) (ι) : k.said j ι = none := Wire.Guard.Desk.unsaid' c.order (w j s) ι
  have off {j} (s : ¬ W j) : (entered k mk W H).seats j = k.seats j := by simp only [entered, if_neg s]
  have hist (j) := entered_field (k := k) (mk := mk) (S := W) (H := H) (·.hist) (fun _ _ => rfl) j
  have dealt (j) := entered_field (k := k) (mk := mk) (S := W) (H := H) (·.dealt) (fun _ _ => rfl) j
  have vows (j) := entered_field (k := k) (mk := mk) (S := W) (H := H) (·.vows) (fun _ _ => rfl) j
  have vow (j) := entered_field (k := k) (mk := mk) (S := W) (H := H) (·.vow) (fun _ _ => rfl) j
  have opening (j) := entered_field (k := k) (mk := mk) (S := W) (H := H) (·.opening) (fun _ _ => rfl) j
  have upto {m j} (u : Upto (entered k mk W H) m j) : Upto k m j := by
    have := entered_round (k := k) (mk := mk) (S := W) (H := H) j
    unfold Upto at u ⊢; rw [this] at u; split_ifs at u with s
    · rw [w j s]; omega
    · exact u
  have names_eq : Wire.Guard.names (entered k mk W H) = Wire.Guard.names k := rfl
  have cell : dealCell T N h (entered k mk W H) = dealCell T N h k := by funext j; simp only [dealCell, dealt h, names_eq]
  have o := c.order
  refine ⟨c.below, c.fell, c.hashes, c.size, ⟨o.safe, fun j => (entered_field (·.me) (fun _ _ => rfl) j).trans (o.me j), fun j => ?_,
    fun j u => ?_, o.out, fun j ι d v m => ?_, fun j u => ?_, o.dealt, o.base, o.within, o.early, fun q j => ?_, o.pact⟩,
    fun m' i j u d hi hj z => ?_, ⟨c.prints.apart, fun q => ?_, fun u => c.prints.unvowed (upto u), fun q => ?_, fun B' q => ?_⟩,
    c.cells.same, c.cells.blind, fun j m => ⟨(c.cells.deals j m).1, fun z u => ((c.cells.deals j m).2 z u).trans (by rw [cell]; rfl)⟩,
    fun m j l => by rw [cell]; exact c.cells.given m j l⟩
  · rw [entered_round]; split_ifs; exacts [.inr ⟨by norm_num, by norm_num⟩, o.range j]
  · rw [entered_field (·.view) (fun _ _ => rfl)]; exact o.blank j (upto u)
  · have s : ¬ W j := fun s => nomatch (none s ι).symm.trans m
    have u := o.sent j ι d v m
    exact ⟨by rw [off s]; exact u.range, by rw [hist]; exact u.name, u.view, u.back, fun l => by rw [dealt]; exact u.dealt l,
      fun l => by rw [vows]; exact u.vows l⟩
  · rw [entered_round] at u
    split_ifs at u with s
    · omega
    · rw [off s]; exact o.now j u
  · rw [entered_round]; split_ifs; exacts [by norm_num, o.idle q j]
  · rcases c.tags m' i j u d hi hj z with ⟨q, made⟩ | past
    · refine .inl ⟨q, ?_⟩
      cases u <;> simp only [Made, vow, opening] at made ⊢ <;> exact made
    · by_cases s : W i
      · rw [w i s] at past; omega
      · exact .inr (by rw [off s]; exact past)
  · rw [vows, hist]; exact c.prints.bound q
  · rw [entered_round] at q
    split_ifs at q with s
    · omega
    · rw [off s]; exact c.prints.vowed q
  · obtain ⟨d, v, r, a₁, a₂, a₃, a₄, a₅⟩ := c.prints.stored B' q
    exact ⟨d, v, r, a₁, a₂, a₃, a₄.trans (opening h).symm, fun j l => by rw [vows]; exact a₅ j l⟩
theorem keeps_name (σ : Names) : Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inr σ) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  rw [error_zero, left_eq, right_eq, middle]
  have l : laid h loads P d b o e y (.inr σ) (B, bare k) = (pure ((), B, bare (if k.named then k else { k with
      named := true, seats := update k.seats h { k.seats h with held := handed N (others N h) σ d.whole h, round := 22 } })) : Pieces Λ T N F _) := by
    simp only [laid, owned, show (bare k).named = k.named from rfl]
    split_ifs <;> rfl
  rw [l]
  split_ifs with m
  · exact still_tie _ c waits
  · exact still_tie _ (Wire.Guard.entered_one ▸ c.enter fun j q => q ▸ waits (by simpa using m)) nofun
theorem keeps_seat (j : Party) (u : Keygen.Whole.Held) : Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.seat j u)) := by
  rintro n ⟨⟨B, _⟩, x⟩ ⟨k, z⟩ ⟨rfl, c⟩ waits
  rw [error_zero, left_eq, right_eq, middle]
  by_cases q : ¬ false ∧ j ∈ honest N k.fallen ∧ j ≠ h ∧ (k.seats j).round = 21
  · have a : entered k k.named (· = j) (fun _ => u) = { k with seats := Wire.seated N h false k.fallen k.seats j u } := by
      simp only [entered, Wire.seated, if_pos q]; congr 1; funext i; rw [update_apply]; split_ifs <;> subst_vars <;> rfl
    refine still_tie (k' := { k with seats := Wire.seated N h false k.fallen k.seats j u }) _ (a ▸ c.enter fun i r => r ▸ q.2.2.2) fun m => ?_
    rw [← a, entered_round, if_neg q.2.2.1.symm]
    exact waits m
  · have a : k = { k with seats := Wire.seated N h false k.fallen k.seats j u } := by rw [Wire.seated, if_neg q]
    exact still_tie (k' := { k with seats := Wire.seated N h false k.fallen k.seats j u }) _ (a ▸ c) (a ▸ waits)
end Graupel.Adaptive.Keygen.RoundsBack.Guard
