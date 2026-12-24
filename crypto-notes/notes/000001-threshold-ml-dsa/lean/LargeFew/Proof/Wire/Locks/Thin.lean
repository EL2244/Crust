import LargeFew.Proof.Wire.Locks.Parts

/-! # The responses at a pass are uniform given their sum -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds coupled_left)
open MoulinCores.Wire.Locks (Reads)
open MoulinCores.Wire.Pads (ro_eq coupled_and)
open LargeTables.Wire.Thin (same_on)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {α : Type} {B : Rec R} {K K' : Cells R} {v : View p} {i : ℕ} {j : p.Signer}

abbrev run (q : OnC R α) (K : Cells R) : PMF (α × Cells R) := lawWith (ro Cell.law) q K
theorem ends_eq {σ : Type} (h : (x : Post R) → σ → OnC R (x.Reply × σ)) (s D test) :
    ends h s D test = mean (lawWith (under (ro Cell.law) h) D (s, fun _ => none)) fun r => lazy Cell.law (test (r.1, r.2.1)) r.2.2 True := by
  rw [ends, Blur.lazy_seq, ← mean_ind_true, mean_bind, mean_lawWith_serve]; simp only [mean_ind_true]
theorem lazy_ret (a : Prop) (K : Cells R) : lazy Cell.law (pure a) K True = ind a := by rw [← mean_ind_true]; exact mean_pure _ _
theorem ends_blur {σ : Type} {h h' : (x : Post R) → σ → OnC R (x.Reply × σ)} (e : ∀ x s, Blur Cell.law (h x s) (h' x s)) (s D test) :
    ends h s D test = ends h' s D test := congrArg (· True) (Blur.serve e D s _ test _)
theorem reads_serve {σ : Type} {A : Cell R → Prop} {h : (x : Post R) → σ → OnC R (x.Reply × σ)} (r : ∀ x s, Reads A (h x s)) (D : Prog (Post R) Post.Reply α) (s) :
    Reads A (D.serve h s) := by
  induction D generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask x f ih => exact (r x s).bind fun _ => ih _ _
theorem reads_bodies {A : Cell R → Prop} {own : (y : Spot p) → OnC R (y.Val R)} (h : ∀ y, Reads A (own y)) : Reads A (bodiesBy own v j) :=
  Reads.bind (LargeTables.Wire.Thin.reads_each fun _ => LargeTables.Wire.Thin.reads_ite ((h _).bind fun _ => (h _).map _) trivial) fun _ => trivial
theorem reads_ownTrue {A : Cell R → Prop} (h : ∀ z, A (.table z)) (y : Spot p) : Reads A (ownTrue y) := by cases y <;> exact reads_table _ h
theorem reads_step {A : Cell R → Prop} {second mid sh y d s} (a : ∀ d' ∈ d, Reads A (closeBy C Cs mid sh s.M y j v d'))
    (b : ∀ y, Reads A ((if second = true then ownSpot else ownTrue : (y : Spot p) → OnC R (y.Val R)) y)) : Reads A (board C Cs second mid sh (.step j v y d) s) := by
  refine Reads.bind ?_ fun _ => (reads_bodies b).bind fun _ => trivial
  cases d with
  | none => exact fun _ => trivial
  | some d => exact (a d rfl).map _
variable (C Cs) in
abbrev partsBoard := board (R := R) C Cs false (midKeys Cs) (byParts C Cs)
variable (C Cs) in
abbrev drawsBoard := board (R := R) C Cs false (midKeys Cs) (byDraws Cs)
theorem late_parts (D : Prog (Post R) Post.Reply Prop) : ends (lateBoard C Cs) {} D (pure ·.1) = ends (partsBoard C Cs) {} D (pure ·.1) := by
  have apart : ∀ c : Cell R, Apart c → ∀ x, c ≠ .table (.streams x) := fun _ a _ e => by subst e; exact a
  have b (x : Post R) (s : St R) : Blur Cell.law ((partsBoard C Cs x s).via split) (lateBoard C Cs x s) := by
    rw [partsBoard, board_split]; exact blur_board false (fun _ _ => .refl _) blur_parts x s
  rw [← ends_blur (h := fun x s => (partsBoard C Cs x s).via split) b, ends, ends,
    ← lazy_split (T := fun _ => none) (q := D.serve (partsBoard C Cs) {} >>= _) ?_ ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, via_bind, via_serve]
  · rfl
  refine (reads_serve (fun x s => ?_) D _).bind fun _ => trivial
  by_cases e : ∃ j v y d, x = .step j v y d
  · obtain ⟨j, v, y, d, rfl⟩ := e
    refine reads_step (fun d _ => reads_close _ nofun (fun _ => reads_mid fun _ _ _ => nofun) (fun _ _ _ => ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩)
      (fun _ _ _ _ _ => nofun) fun _ _ => nofun) fun y => ?_
    cases y with
    | tell => exact ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩
    | body v i j =>
      refine reads_onC (Reads.bind (p := chain v i j) (Reads.bind ?_ fun _ => ⟨nofun, fun _ => trivial⟩) fun _ => ⟨nofun, fun _ => trivial⟩)
      generalize List.range i = L
      induction L with
      | nil => trivial
      | cons n L ih => rw [List.mapM_cons]; exact ⟨nofun, fun _ => ⟨nofun, fun _ => ih.bind fun _ => trivial⟩⟩
  · exact reads_mono apart (reads_apart _ _ _ x s fun j v y d h => e ⟨j, v, y, d, h⟩)

theorem split_eq {A : Type} [AddCommGroup A] {H : Finset p.Signer} {h : p.Signer} (m : h ∈ H) (Z : A) (t : p.Signer → A) :
    Sums.split H h Z t = t + Pi.single h (Z - ∑ l ∈ H, t l) := by
  funext l
  rw [Sums.split, Pi.add_apply]; split_ifs with c
  · subst c; rw [Pi.single_eq_same, ← add_sum_erase H t m]; abel
  · rw [Pi.single_eq_of_ne c, add_zero]
theorem mean_split {A : Type} [AddCommGroup A] [Fintype A] {H : Finset p.Signer} {h : p.Signer} (m : h ∈ H) (m' : j ∈ H) (Z : A) (F : (p.Signer → A) → ℝ≥0∞) :
    mean (unif (p.Signer → A)) (fun t => F (Sums.split H h Z t)) = mean (unif (p.Signer → A)) fun t => F (Sums.split H j Z t) := by
  have sum (a b : p.Signer) (ma : a ∈ H) (mb : b ∈ H) (t : p.Signer → A) (c : A) : ∑ l ∈ H, (t + Pi.single a c - Pi.single b c : p.Signer → A) l = ∑ l ∈ H, t l := by
    simp [sum_sub_distrib, sum_add_distrib, ma, mb]
  let e : (p.Signer → A) ≃ (p.Signer → A) :=
    ⟨fun t => t + Pi.single h (Z - ∑ l ∈ H, t l) - Pi.single j (Z - ∑ l ∈ H, t l), fun t => t + Pi.single j (Z - ∑ l ∈ H, t l) - Pi.single h (Z - ∑ l ∈ H, t l),
      fun t => by dsimp only; rw [sum h j m m']; abel, fun t => by dsimp only; rw [sum j h m' m]; abel⟩
  rw [← mean_unif_equiv e fun t => F (Sums.split H j Z t)]
  refine congrArg _ (funext fun t => congrArg F ?_)
  rw [split_eq m, split_eq m']
  simp only [e, Equiv.coe_fn_mk, sum h j m m']; abel
/-- The place of a masked position. -/
theorem place_of (F : Fine R C Cs C') (s : Sound R v) (fits : Fits v.list.coin.1) (h : i < v.picks.length) : ∃ z, place R v i = some z ∧
    (v.list.at i).attempt = nameOf v.list.coin.1.attempts z.1 z.2 ∧ z.1 ∈ v.list.coin.1.groups ∧ z.2.val < v.list.coin.1.slots := by
  obtain ⟨z, m, n, lt, a, b⟩ := s.items.2 _ (s.at_mem h)
  have := lt.trans_le (F.rings.slots _ _ fits.1.2).2
  exact ⟨(z.1, ⟨n, this⟩), by simp [place, a, b, this], a, (mem_product.1 (fits.2.2.2 m)).1, lt⟩
theorem mean_noise (F : Fine R C Cs C') {x : p.Req} {z : Fin p.most × Slot R} (e : place R v i = some z) (a : z.1 ∈ x.groups) (b : z.2.val < x.slots) (S : Piece p)
    (G : (p.Signer → Vec 5 Fq) → ℝ≥0∞) :
    mean (unif (Piece p)) (fun N => G fun l => response (weigh x C (glue (R := R) S N l)) v i) = mean (unif (p.Signer → Vec 5 Fq)) G := by
  let O := Line.senders (R := R) x (.noise z.1 z.2) \ C
  obtain ⟨a₀, m⟩ : O.Nonempty := by
    have c₁ : #(Line.senders (R := R) x (.noise z.1 z.2)) = p.T₁ := (card_image_of_injective _ (F.ok.distinct _ _)).trans ((F.ok.base.panels 0).1 0)
    have c₂ : p.f + 1 ≤ p.T₁ := F.ok.base.sizes.2.1
    have c₃ := (card_le_card F.sub).trans_eq F.card
    exact card_pos.1 (lt_of_lt_of_le (by omega) (le_card_sdiff ..))
  let f : Piece p →+ (p.Signer → Vec 5 Fq) := AddMonoidHom.mk' (fun N l => ∑ a ∈ O, N a l) fun N N' => by funext l; simp [sum_add_distrib]
  have onto : Surjective f := fun t => ⟨Pi.single a₀ t, by
    funext l
    exact (sum_eq_single_of_mem a₀ m fun b _ n => by rw [Pi.single_eq_of_ne n]; rfl).trans (by rw [Pi.single_eq_same])⟩
  have form (N : Piece p) : (fun l => response (weigh x C (glue (R := R) S N l)) v i) = f N + fun l => response (weigh x C (glue (R := R) S 0 l)) v i := by
    funext l
    unfold place at e
    unfold response atPlace
    dsimp only at e ⊢
    split_ifs at e with c
    cases e
    rw [Pi.add_apply, dif_pos c, dif_pos c, add_comm (f N l), add_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [weigh, Line.Used, a, b, and_self, if_true, Line.weight, glue, Pi.zero_apply, sum_const_zero, zero_add]
    rfl
  exact (congrArg _ (funext fun N => congrArg G (form N))).trans ((Guess.mean_onto f onto fun t => G (t + _)).trans (Guess.mean_shift _ G))
def Whole (c : Cell R) : Prop := ∀ x o, c ≠ .part x o
theorem parts_coupled (F : Fine R C Cs C') (m : j ∈ honest Cs v) {z : Fin p.most × Slot R} (e : place R v i = some z) (a : z.1 ∈ v.list.coin.1.groups)
    (b : z.2.val < v.list.coin.1.slots) (new : K (.part v.list.coin.1 (some z)) = none) (Z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r'.2 = K' ∧ ∀ c, c ≠ .part v.list.coin.1 none → c ≠ .part v.list.coin.1 (some z) → r.2 c = K c) 1 0
      (run (byParts C Cs v i j Z) K) (run (byDraws Cs v i j Z) K') := by
  obtain ⟨h, hm⟩ := min_of_mem m
  rw [byParts, run, lawWith_seq, cell, lawWith_call, ro_eq, PMF.bind_map]
  refine coupled_left _ fun S _ G G' _ le => ?_
  have sh (t) : shared Cs v Z t = Sums.split (honest Cs v) h Z t := by funext l; rw [shared, hm]; rfl
  rw [one_mul, add_zero, Function.comp, mean_lawWith_seq, cell, lawWith_call, e, ro_none _ ((update_of_ne (by nofun) ..).trans new), mean_map, byDraws, run,
    mean_lawWith_map, mean_lawWith_sample, ← mean_split (mem_of_min hm) m Z fun t => G' (t, K'), ← mean_noise F e a b S fun t => G' (Sums.split _ h Z t, K')]
  exact mean_mono _ fun N _ => (mean_pure _ _).trans_le (le _ _ ⟨sh _, rfl, fun c n n' => (update_of_ne n' ..).trans (update_of_ne n ..)⟩)
/-- The tables agree off the parts, and the part of an attempt is read at its pass. -/
def Spent (W : MoulinTables.Name → Prop) (K K' : Cells R) : Prop :=
  (∀ c, Whole c → K c = K' c) ∧ ∀ x z, K (.part x (some z)) ≠ none → W (nameOf x.attempts z.1 z.2)
theorem Spent.run {W} (h : Spent W K K') {q : OnC R α} (r : Reads Whole q) : Coupled (fun a b => a.1 = b.1 ∧ Spent W a.2 b.2) 1 0 (run q K) (run q K') :=
  (same_on r h.1).mono (fun _ _ ⟨⟨e, x, y⟩, _⟩ => ⟨e, x, fun w z n => h.2 w z (y _ (fun c => c _ _ rfl) ▸ n)⟩) le_rfl le_rfl
theorem whole_table (z : Table R) : Whole (.table z) := fun _ _ => nofun
theorem thin_close (F : Fine R C Cs C') (gd : Good C Cs k B) {y d} (a : B.Allows C Cs k (.step j v y (some d))) (M : Sums R) (h : Spent (· ∈ B.won) K K') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Spent (· ∈ (B.after (.step j v y (some d)) 0).won) r.2 r'.2) 1 0
      (run (closeBy C Cs (midKeys Cs) (byParts C Cs) M y j v d) K) (run (closeBy C Cs (midKeys Cs) (byDraws Cs) M y j v d) K') := by
  obtain ⟨a₁, -, s, -, -, -, ⟨J, e, -, sh⟩, fr⟩ := id a
  have lt {i : Fin 16} (n : (d.2 i).join ≠ none) : i.val < v.picks.length := by
    rw [(sh d rfl i).2] at n
    split_ifs at n with c
    exacts [c.1.2.trans_le ((answered_le v).trans s.told_le'), (n rfl).elim]
  have seq {β γ : Type} {q : OnC R β} {f f' : β → OnC R γ} {Rel K K'} (h : Spent (· ∈ B.won) K K') (r : Reads Whole q)
      (c : ∀ b L L', Spent (· ∈ B.won) L L' → Coupled Rel 1 0 (run (f b) L) (run (f' b) L')) : Coupled Rel 1 0 (run (q >>= f) K) (run (q >>= f') K') :=
    coupled_congr (lawWith_seq ..) (lawWith_seq ..) (coupled_seq (h.run r) fun a b e => e.1 ▸ c _ _ _ e.2)
  refine seq h (reads_table _ whole_table) fun f _ _ h => seq h (reads_mid fun _ _ _ => whole_table _) fun _ _ _ h => seq (q := sample _) h (fun _ => trivial)
    fun _ _ _ h => seq (q := sample _) h (fun _ => trivial) fun _ _ _ h => seq h (reads_table _ whole_table) fun _ L L' h => ?_
  refine coupled_congr (lawWith_seq ..) (lawWith_seq ..) (coupled_seq (coupled_fold (fun I (r r' : Sums R × Cells R) => I.Nodup ∧ r.1 = r'.1 ∧
    Spent (fun n => n ∈ B.won ∨ ∃ i : Fin 16, i ∉ I ∧ (d.2 i).join ≠ none ∧ n = (v.list.at i).attempt) r.2 r'.2) (fun i I r r' ⟨nd, q, t⟩ => ?_) _
    ⟨List.nodup_finRange 16, rfl, h.1, fun x z n => .inl (h.2 x z n)⟩) fun r r' ⟨_, q, t⟩ => Coupled.pure ⟨by rw [q], t.1, fun x z n => ?_⟩)
  swap
  · exact (t.2 x z n).imp_right fun ⟨i, _, b, c⟩ => ⟨d, rfl, i, b, c⟩
  obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
  have t' : Spent (fun n => n ∈ B.won ∨ ∃ i : Fin 16, i ∉ I ∧ (d.2 i).join ≠ none ∧ n = (v.list.at i).attempt) r.2 r'.2 :=
    ⟨t.1, fun x z n => (t.2 x z n).imp_right fun ⟨i', a, b⟩ => ⟨i', fun m => a (List.mem_cons_of_mem _ m), b⟩⟩
  rcases z : (d.2 i).join with _ | Z
  · exact Coupled.pure ⟨nd, q, t'⟩
  have pass : (d.2 i).join ≠ none := by rw [z]; nofun
  obtain ⟨w, pl, nm, b₁, b₂⟩ := place_of F s (gd.jobs _ _ e).1 (lt pass)
  rw [Option.elim_some, Option.elim_some, lawWith_seq, lawWith_seq, ← q]
  refine coupled_seq (parts_coupled F a₁ pl b₁ b₂ (by_contra fun n => ?_) _) ?_
  · rcases t.2 _ _ n with c | ⟨i', a, b, c⟩
    · exact (fr d rfl).2.2 i pass (nm ▸ c)
    · exact a (Fin.ext (s.at_inj (lt pass) (lt b) (.inr (nm.trans c))) ▸ List.mem_cons_self)
  rintro ⟨u, L₁⟩ ⟨_, _⟩ ⟨rfl, rfl, off⟩
  refine (Spent.run ⟨fun c wc => (off c (wc _ _) (wc _ _)).trans (t.1 c wc), fun x z' n => ?_⟩ (reads_table _ whole_table)).mono (fun _ _ e => ⟨nd, e⟩) le_rfl le_rfl
  by_cases c : Cell.part x (some z') = .part v.list.coin.1 (some w)
  · cases c; exact .inr ⟨i, ni, pass, nm.symm⟩
  · exact t'.2 x z' (off (.part x (some z')) nofun c ▸ n)
theorem parts_le (F : Fine R C Cs C') {D : Prog (Post R) Post.Reply Prop} (fair : Sum.Always C Cs k D {}) :
    ends (partsBoard C Cs) {} D (pure ·.1) ≤ ends (drawsBoard C Cs) {} D (pure ·.1) := by
  simp only [ends_eq, lazy_ret]
  refine (fair_le (Inv := fun B (s t : St R × Cells R) => s.1 = t.1 ∧ Good C Cs k B ∧ Spent (· ∈ B.won) s.2 t.2) (Bad := fun _ => False) (Ψ := fun _ => 0)
    (fun B x s t a ⟨e, gd, h⟩ => ⟨0, fun _ => by simp, Coupled.map ?_⟩) (fun _ _ => False.elim) (fun _ => ind_le_one _) (fun _ _ _ _ _ => le_rfl) (fun _ => False.elim)
    D fair ⟨rfl, .start, fun _ _ => rfl, fun _ _ n => (n rfl).elim⟩).trans_eq (add_zero _)
  rw [e]
  refine Coupled.mono (Rel := fun r r' => r.1 = r'.1 ∧ Spent (· ∈ (B.after x r.1.1).won) r.2 r'.2) ?_
    (fun r r' c => .inr ⟨by rw [c.1], by rw [c.1], gd.after a _, c.2⟩) le_rfl le_rfl
  by_cases z : ∃ j v y d, x = .step j v y d
  · obtain ⟨j, v, y, d, rfl⟩ := z
    simp only [partsBoard, drawsBoard, board]
    refine coupled_congr (lawWith_seq ..) (lawWith_seq ..) (coupled_seq (Rel := fun r r' => r.1 = r'.1 ∧
      Spent (· ∈ (B.after (.step j v y d) 0).won) r.2 r'.2) ?_ fun r r' c => ?_)
    · cases d with
      | none => exact (Spent.run ⟨h.1, fun x z n => .inl (h.2 x z n)⟩ fun _ => trivial)
      | some d =>
        exact coupled_congr (lawWith_map ..) (lawWith_map ..) (Coupled.map ((thin_close F gd a _ h).mono (fun _ _ c => ⟨by rw [c.1], c.2⟩) le_rfl le_rfl))
    · rw [c.1]; exact c.2.run ((reads_bodies (reads_ownTrue whole_table)).bind fun _ => trivial)
  · have n : ∀ j v y d, x ≠ .step j v y d := fun j v y d h => z ⟨j, v, y, d, h⟩
    have same : partsBoard C Cs x t.1 = drawsBoard C Cs x t.1 := by cases x <;> first | exact (n _ _ _ _ rfl).elim | rfl
    rw [same]
    exact (h.run (reads_mono (fun _ a _ _ e => by subst e; exact a) (reads_apart _ _ _ x _ n))).mono
      (fun r _ c => ⟨c.1, c.2.1, fun y w m => (later B x _).won (c.2.2 y w m)⟩) le_rfl le_rfl

/-- A board on the tables runs on cells as on the tables. -/
theorem lifted_coupled (q : OnCells R α) {T : Tab (Table.Val (R := R))} (h : ∀ z, K (.table z) = T z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∀ z, r.2 (.table z) = r'.2 z) 1 0 (run (q.via fun z => cell (.table z)) K) (lawWith (ro Table.law) q T) := by
  have := coupled_via (ν := Table.law) (ν' := Cell.law) Cell.table (fun _ _ => Cell.table.inj) (fun _ => .refl _) (fun _ => PMF.map_id _) q (K := K) (T := T)
    fun z => (Option.map_id_apply ..).trans (h z)
  exact (coupled_congr (by simp only [Equiv.coe_refl, id_map]; rfl) rfl this).mono (fun _ _ c => ⟨c.1, fun z => (Option.map_id_apply ..).symm.trans (c.2.1 z)⟩) le_rfl le_rfl
theorem draws_eq {x : Post R} (a : B.Allows C Cs k x) (s : St R) : (fun r => (r.1, r.2.M)) <$> drawsBoard C Cs x s = lifted (Sum.lean C Cs) x s.M := by
  cases x with
  | other z => simp only [drawsBoard, board, if_pos (show Toss.Mine z from a)]; rfl
  | hash z =>
    simp only [drawsBoard, board, Bool.false_eq_true, false_and, if_false, Functor.map_map]
    cases z <;> simp only [lifted, Sum.lean, onC_eq, onC_map, readH] <;> rfl
  | hand => simp only [drawsBoard, board, Functor.map_map, lifted, Sum.lean, onC_eq]; exact id_map _
  | respond => rfl
  | «show» => simp only [drawsBoard, board, Bool.false_eq_true, if_false]; split_ifs <;> rfl
  | step j v y d =>
    simp only [drawsBoard, board, Bool.false_eq_true, if_false, lifted, Sum.lean, onC_eq, Sums.fake, onC_seq, onC_bodies, map_bind, map_pure]
    cases d with
    | none => rfl
    | some d => simp only [Option.elim_some, onC_map, onC_closing, bind_map_left]; rfl
theorem draws_le {D : Prog (Post R) Post.Reply Prop} (fair : Sum.Always C Cs k D {}) : ends (drawsBoard C Cs) {} D (pure ·.1) ≤ win (Sum.lean C Cs) {} D := by
  simp only [ends_eq, lazy_ret, win_eq]
  refine (fair_le (Inv := fun _ (s : St R × Cells R) (t : Sums R × Tab Table.Val) => s.1.M = t.1 ∧ ∀ z, s.2 (.table z) = t.2 z) (Bad := fun _ => False) (Ψ := fun _ => 0)
    (fun B x s t a ⟨e, h⟩ => ⟨0, fun _ => by simp, Coupled.map ?_⟩) (fun _ _ => False.elim) (fun _ => ind_le_one _) (fun _ _ _ _ _ => le_rfl) (fun _ => False.elim)
    D fair ⟨rfl, fun _ => rfl⟩).trans_eq (add_zero _)
  have := lifted_coupled (Sum.lean C Cs x t.1) h
  rw [← e, ← lifted, ← draws_eq a, run, lawWith_map, ← PMF.map_id (lawWith (ro Table.law) _ _)] at this
  rw [← e]
  exact this.of_map.mono (fun r r' c => .inr ⟨congrArg Prod.fst c.1, congrArg Prod.snd c.1, c.2⟩) le_rfl le_rfl
theorem late_lean (F : Fine R C Cs C') {D : Prog (Post R) Post.Reply Prop} (fair : Sum.Always C Cs k D {}) :
    ends (lateBoard C Cs) {} D (pure ·.1) ≤ win (Sum.lean C Cs) {} D := (late_parts D).trans_le ((parts_le F fair).trans (draws_le fair))

end LargeFew.Wire.Locks
