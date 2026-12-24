import MoulinMajority.Counted.Kept.Proof.ShelfCode
open Cost MoulinMajority.Counted.Forgery.Ans
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept.Gen
open Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy MoulinMajority.Counted.Forgery.Ans
variable {low : Bool} {a g : ℕ} {τ : Shape} {A K X Y : Ab'} {b c c' : Code} {i k m m' r s w w' z : ℕ} {f q h e : ℕ → ℕ} {T : Val} {L : Lent}

abbrev laneAb (K : Ab') (w : ℕ) : Ab' := node (Ab'.span 1 1) (node K (kn (num w)))
theorem out_lane {t : Shape} (p : (laneAb K w).Has t) (hw : w < 2 ^ 32) : (lanes low a 0 2 τ).out (some 18) t = some (.bits w) := by
  rcases t with (_ | _) | ⟨n, t⟩ | _ | _
  · exact p.1.elim
  · obtain ⟨_, -, -, e⟩ := p.2.1; cases e
  · obtain ⟨i, h1, h2, e⟩ := p.2.1
    obtain rfl : i = 1 := by omega
    have u : t.right = .known (num w) := p.2.2.2.2
    refine (if_pos (.inl ⟨e, rfl, rfl⟩)).trans ((lends_out (.inl rfl)).trans ?_)
    rw [out_one (by rw [u]; exact Nat.size_le.2 hw), u]; rfl
  all_goals exact p.1.elim
theorem lz_lane [Wire' (laneAb K w) r] [Txt' (laneAb K w) k] [hz : Siz (laneAb K w) z] (hw : w < 2 ^ 32) :
    Lz' (lanes low a 0 2 τ) a g (.keep 18) (laneAb K w) (Ab'.nat w 0)
       (fun D => D.gate' (r + k + (D.cut (w + 1) + 3201) + g * ((z - 1) / 1088 + max 1 ((D.cut (w + 1) + 1086) / 1088))) + 1) (ask' · .all) := ⟨fun t p => by
  rw [lay, called, out_lane p hw]
  refine good_laid' (has_bits' le_rfl) (fun _ => by omega) fun d D le nz _ => ⟨?_, ask_le' le nz trivial⟩
  have a1 := has_whole p; have a2 := (has_reads' (has_bits' (s := 0) (le_refl w)) le).trans (rd_nat' D); have a3 := (has_text p).2.trans hz.out
  have a4 := cut_le' le (show (Shape.bits w).width + 1 ≤ w + 1 from Nat.succ_le_succ (has_width' (has_bits' (s := 0) le_rfl)).1)
  have := gate_le' le nz (show t.whole + ((Shape.bits w).reads d + 3200) + g * ((t.size - 1) / 1088 + max 1 (squeezed 0 (.bits w) d)) ≤
    r + k + (D.cut (w + 1) + 3201) + g * ((z - 1) / 1088 + max 1 ((D.cut (w + 1) + 1086) / 1088)) from
      add_le_add (add_le_add a1 (by omega)) (Nat.mul_le_mul_left g (by simp only [squeezed]; omega)))
  change 0 + 1 + (t.whole + ((Shape.bits w).reads d + 3200) + g * ((t.size - 1) / 1088 + max 1 (squeezed 0 (.bits w) d))) ≤ _
  omega⟩
def once (n x : ℕ) : ℕ := if n = 0 then 0 else x
theorem nz_lane (H : Gt' (lanes low a 0 2 τ) a g c X (laneAb K w) m) [Wire' (laneAb K w) r] [Txt' (laneAb K w) k] [Siz (laneAb K w) z] (hw : w < 2 ^ 32) :
    Nz (lanes low a 0 2 τ) a g (onLane c) (node X Y) w 0 (fun n => m + 4 + once n (r + k + 3201) + min n (w + 1)) (sponge z w) fun _ => 0 := by
  refine ⟨_, _, lz_comp (h' := lz_comp (h' := lz_fst) (h := .of H)) (h := lz_lane hw), fun d n l => ⟨?_, ask_under ⟨le_rfl, Need.le_all' _, trivial⟩⟩⟩
  beta_reduce
  have := gate_lev l (r + k + (d.cut (w + 1) + 3201) + g * ((z - 1) / 1088 + max 1 ((d.cut (w + 1) + 1086) / 1088)))
  have := cut_lev d w; have := cut_most' d (w + 1)
  have := Nat.mul_le_mul_left g (show (z - 1) / 1088 + max 1 ((d.cut (w + 1) + 1086) / 1088) ≤
    (z - 1) / 1088 + max 1 ((min n (w + 1) + 1086) / 1088) by omega)
  unfold sponge once; split_ifs at * <;> omega
instance gt_lane [Circuit.Small w] [e : NeZero w] [Wire' (laneAb K w) r] [Txt' (laneAb K w) k] [Siz (laneAb K w) z] :
    Gt' (lanes low a 0 2 τ) a g (.keep 18) (laneAb K w) (reg w) (r + k + (w + 2 + 3200) + 1 + g * ((z - 1) / 1088 + max 1 ((w + 1087) / 1088))) :=
  gt_called (j := some 18) (fun _ => rfl) fun t p => ⟨.bits w, out_lane p (Nat.size_le.1 (Circuit.Small.out (n := w))), reg_bits e.pos le_rfl,
    fun d => ⟨Nat.add_le_add_right (bits_facts le_rfl d).1 3200, (bits_facts le_rfl d).2⟩⟩
theorem tot_digest (H : Nz (lanes low a 0 2 (.table T (.bits w'))) a g c (node X (Ab'.span w' w')) w s f q h) (hw : 1088 ≤ w')
    [Live' K] [Wire' K r] [Txt' K k] [hz : Siz K z] :
    Tot (lanes low a 0 2 (.table T (.bits w'))) a g (.comp c (.pair .fst (.comp (.keep 17) .snd))) (node X (node (kn (num 1)) K)) w s
      (fun n => f n + r + k + 3210) (fun n => q n + ((z + 2) / 1088 + 1)) fun n => 641 + min (h n) (w' + 1) + 2 * a := by
  obtain ⟨F, N, h1, h2⟩ := H
  have rd (D : Need) : (Ab'.span w' w').rd D ≤ D.cut (w' + 1) + 1 := by cases D; exacts [Nat.zero_le _, le_rfl, le_rfl]
  have call : Lz' (lanes low a 0 2 (.table T (.bits w'))) a g (.keep 17) (node (kn (num 1)) K) (Ab'.span w' w')
      (fun D => r + k + 3205 + (641 + D.cut (w' + 1) + 2 * a) * a + g * ((z + 2) / 1088 + 1)) (ask' · .all) := ⟨fun t p => by
    have l := Live'.out _ p
    have o : (lanes low a 0 2 (.table T (.bits w'))).out (some 17) t = some (.bits w') := by
      rcases t with _ | ⟨n, t⟩ | _ | _
      · cases l
      · exact if_pos ⟨.inr ⟨1, by decide, p.2.1⟩, by rw [width_word]; exact hw⟩
      all_goals exact p.1.elim
    have u : (Ab'.span w' w').Has (.bits w') := span_bits (by omega) le_rfl le_rfl
    rw [lay, called, o]
    refine good_laid' u (fun _ => by omega) fun d D le nz _ => ⟨?_, ask_le' le nz trivial⟩
    have a1 := has_whole p; have a2 := (has_reads' u le).trans (rd D); have a3 := (has_text p).2; have := hz.out
    simp only [siz, Val.size, Nat.size_one] at a1 a3
    have := Nat.mul_le_mul_right a (show 640 + (Shape.bits w').reads d + 2 * a ≤ 641 + D.cut (w' + 1) + 2 * a by omega)
    have := Nat.mul_le_mul_left g (show (t.size - 1) / 1088 + max 1 1 ≤ (z + 2) / 1088 + 1 by omega)
    change 0 + 1 + (t.whole + ((640 + (Shape.bits w').reads d + 2 * a) * a + 3200) + g * ((t.size - 1) / 1088 + max 1 1)) ≤ _
    omega⟩
  refine ⟨_, _, lz_comp (h' := lz_pair (h := lz_fst) (h' := lz_comp (h' := lz_snd) (h := call))) (h := h1), fun d n l => ?_⟩
  have u := h2 d n l
  have v : (N d).snd.cut (w' + 1) ≤ h n := tot_read.cut_of (Y := X) (snd_le' u.2)
  have := cut_most' (N d).snd (w' + 1)
  have := Nat.mul_le_mul_right a (show 641 + (N d).snd.cut (w' + 1) + 2 * a ≤ 641 + min (h n) (w' + 1) + 2 * a by omega)
  have := u.1
  beta_reduce; rw [Nat.mul_add g (q n)]; omega
theorem tot_test (B : Gt' L a g b A (kn (num i)) m) (H : Tot L a g (if i = 0 then c' else c) A w s f q e) :
    Tot L a g (.ite b c c') A w s (fun n => f n + m + 1) q e := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨fun D => F D + m + 1, N, ⟨fun t p => ?_⟩, fun d n l => by have := h2 d n l; dsimp only; omega⟩
  obtain ⟨z, hz, z1, z2⟩ := B.out t p; obtain ⟨y, k1, k2, k3⟩ := h1.out t p
  have := z2 .none
  have G : Good' (laid y.out (z.pre + y.pre) y.back) (Ab'.nat w s) (fun D => F D + m + 1) N := good_laid' k2
    (fun D => by have := (k3 _ _ (none_le' D)).1; omega) fun d D e _ _ => ⟨by have := (k3 _ _ e).1; omega, (k3 _ _ e).2⟩
  split_ifs at k1 with j
  · rw [lay_else' hz (j ▸ z1) k1]; exact G
  · rw [lay_then' hz (fun _ _ _ e => by rw [e] at z1; cases z1) (by rw [show z.out = _ from z1]; exact fun e => j (num.inj (Option.some.inj e))) k1]
    exact G

variable {K' : Ab'} {r' k' z' : ℕ} [Wire' (laneAb K 10240) r] [Txt' (laneAb K 10240) k] [Siz (laneAb K 10240) z]
  [Wire' (laneAb K' 268425216) r'] [Txt' (laneAb K' 268425216) k'] [Siz (laneAb K' 268425216) z']
theorem nz_twoL : Nz (lanes low a 0 2 τ) a g twoL (node (node (laneAb K 10240) (laneAb K' 268425216)) Y) 268435457 0
    (fun n => r + k + 3240 + once (Forgery.Ans.skip (n - 10240)) (r' + k' + 3201) + (min n 10241 + min n 10240 + min (Forgery.Ans.skip (n - 10240)) 268425217 + min n 268435456))
    (fun n => sponge z 10240 n + sponge z' 268425216 (Forgery.Ans.skip (n - 10240))) fun _ => 0 :=
  (nz_add (nz_lane gt_fst (by decide)) (nz_shlLive (nz_lane gt_snd (by decide)) (Gt'.sh inferInstance) (by decide) (by decide)) (by decide) (by decide)).le
    (by decide) le_rfl fun n => ⟨by have : once n (r + k + 3201) ≤ r + k + 3201 := by { unfold once; split_ifs <;> omega }; omega, le_rfl, by omega⟩
theorem nz_heldL : Nz (lanes low a 0 2 τ) a g (joinC lowL highL) (node (node (laneAb K 10240) (laneAb K' 268425216)) (Ab'.span 268435457 268435457)) 268435457 0
    (fun n => r + k + 3400 + once (Forgery.Ans.skip (n - 10240)) (r' + k' + 3201) + (3 * min n 10241 + min n 268435456 + 2 * min (n - 10240) 268425217))
    (fun n => sponge z 10240 n + sponge z' 268425216 (Forgery.Ans.skip (n - 10240))) fun n => max 2 (n + 1) := by
  have x (i : ℕ) (hk : i < 2 ^ 20) := (nz_rest (L := lanes low a 0 2 τ) (a := a) (g := g) (X := node (laneAb K 10240) (laneAb K' 268425216))
    (w := 268435457) (s := 0) (by decide) hk).from (nodes (.refl _) (span_in (l := 268435457) le_rfl))
  have lo := nz_ite (nz_held (ok := .comp .fst .fst) ((Gt'.into inferInstance (span_in le_rfl)).le (by decide)))
    ((nz_low (x 1 (by decide)) (k := 10240) (by decide) (by decide)).le (w' := 10240) (s' := 0) (by decide) (by decide) fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (nz_lane (c := .fst) gt_fst (by decide)) (by decide)
  have hi := nz_ite (nz_held (ok := .comp .fst .snd) ((Gt'.into inferInstance (span_in le_rfl)).le (by decide)))
    ((x 10241 (by decide)).le (w' := 268425216) (s' := 0) (by decide) (by decide) fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (nz_lane (c := .snd) gt_snd (by decide)) (by decide)
  have sh : Sh' (lanes low a 0 2 τ) a g highL (node (node (laneAb K 10240) (laneAb K' 268425216)) (Ab'.span 268435457 268435457)) (reg 268425216) :=
    by have := Gt'.sh (inferInstance : Gt' (lanes low a 0 2 τ) a g highL (node (node (laneAb K 10240) (laneAb K' 268425216)) (Ab'.span 268435457 268435457)) _ _)
       exact this.into (reg_le (by decide))
  refine (nz_add lo (nz_shlLive hi sh (by decide) (k := 10240) (by decide)) (by decide) (by decide)).le (by decide) le_rfl fun n => ?_
  clear x lo hi sh
  simp +ground only []
  have e₂ : Forgery.Ans.skip (n - 10240) ≤ n - 10240 := by unfold Forgery.Ans.skip; split_ifs <;> omega
  have : once n (r + k + 3201) ≤ r + k + 3201 := by unfold once; split_ifs <;> omega
  refine ⟨?_, by simp only [Nat.zero_add]; exact le_rfl, ?_⟩
  · generalize 268425217 = W; generalize 268435456 = W'; omega
  · clear e₂; generalize e : 10240 = V; generalize e' : 10241 = V'; unfold Forgery.Ans.skip; split_ifs <;> omega
end MoulinMajority.Counted.Kept.Gen
