import MoulinHelped.Proof.KemSeedTool
import MoulinHelped.Proof.LinkHideRest
import MoulinHelped.Proof.LinkHpairBox
import MoulinHelped.Proof.LinkNameRight
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Hpair
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open MoulinHelped.Linking.Hide (Only)
variable {G : Setup} {β γ : Type} {M n m : ℕ} {ok : Prop}

def Kept (M : ℕ) (z : Cell ⊕ Names) : Prop := upto M z = call z
structure Twin (M : ℕ) (ok : Prop) (p q : Lv β) (n : ℕ) : Prop where
  (eq : p = q.via (upto 0)) (only : ok → Only (Kept M) q) (calls : Law.Calls (fun _ => true) q n)
theorem Twin.ret (b : β) : Twin M ok (pure b) (pure b) n := ⟨rfl, fun _ => trivial, trivial⟩
theorem Twin.mono {p q : Lv β} (h : Twin M ok p q n) (l : n ≤ m := by decide) : Twin M ok p q m := ⟨h.eq, h.only, Law.calls_mono h.calls l⟩
theorem Twin.bind {p q : Lv β} {f g : β → Lv γ} (h : Twin M ok p q n) (u : ∀ b, Twin M ok (f b) (g b) m) :
    Twin M ok (p >>= f) (q >>= g) (n + m) :=
  ⟨by rw [h.eq, Hop.via_bind]; exact congrArg _ (funext fun b => (u b).eq), fun o => (h.only o).bind fun b => (u b).only o,
    calls_le h.calls (fun b => (u b).calls) le_rfl⟩
theorem Twin.map {p q : Lv β} (f : β → γ) (h : Twin M ok p q n) : Twin M ok (f <$> p) (f <$> q) n := h.bind (m := 0) fun _ => .ret _
theorem Twin.each {f g : Fin m → Lv β} (h : ∀ i, Twin M ok (f i) (g i) n) : Twin M ok (Common.each m f) (Common.each m g) (m * n) :=
  ⟨by rw [via_each]; exact congrArg _ (funext fun i => (h i).eq), fun o => .each fun i => (h i).only o, calls_each fun i => (h i).calls⟩
theorem Twin.draw (p : PMF β) : Twin M ok (sample p) (sample p) n := ⟨rfl, fun _ _ => trivial, fun _ _ => trivial⟩
theorem Twin.cell (z : Cell ⊕ Names) (h : ∀ N, Kept N z) : Twin M ok (.ask z .ret) (.ask z .ret) 1 :=
  ⟨(h 0).symm.trans (via_call _ z).symm, fun _ => ⟨h M, fun _ => trivial⟩, calls_one z⟩
theorem twin_pub (f) : Twin M ok (pub f) (pub f) 1 := .cell _ fun _ => rfl
theorem kept_own {x : Place} (h : x.1 ≠ 1) (N : ℕ) : Kept N (.inl (.own x)) := if_neg fun u => h u.1
theorem twin_own {x : Place} (h : x.1 ≠ 1) : Twin M ok (own x) (own x) 1 := .cell _ (kept_own h)
theorem twin_kemAt (e y) : Twin M ok (kemAt 3 e y) (kemAt 4 e y) 1 := by
  cases e
  exacts [twin_own (x := (0, _, _, _)) (show (0 : Fin 3) ≠ 1 by decide), twin_pub _]
variable (s : HiddenStore G)
theorem twin_pairAt (e w y) (h : ok → ∀ c, e = .inl c → c < M) : Twin M ok (pairAt 3 s e w y) (pairAt 4 s e w y) 1 := by
  rcases e with c | b
  · refine ⟨?_, fun o => ⟨if_neg fun u => (h o c rfl).not_ge u.2, fun _ => trivial⟩, calls_one _⟩
    have : upto 0 (.inl (.own (1, c, label w, y))) = bytesOf (.pair c) >>= fun b => pub (.prf b (label w) y) := by
      rw [upto, if_pos ⟨rfl, Nat.zero_le _⟩]
    exact ((via_call (upto 0) (.inl (.own (1, c, label w, y)))).trans this).symm
  · exact twin_pub _
theorem twin_nameOf (c) (h : ok → ∀ x ∈ s.made, x.1.1 < M) : Twin M ok (nameOf 3 s c) (nameOf 4 s c) 1 := by
  unfold nameOf
  cases e : s.made.find? (·.2 = c) with
  | none => exact (Twin.cell (.inr (.name c)) fun _ => rfl).map _
  | some x => exact (twin_pairAt s _ _ _ fun o _ u => Sum.inl.inj u ▸ h o x (List.mem_of_find?_eq_some e)).map _
theorem twin_named (e : ℕ ⊕ Bytes) (h : ok → ∀ x ∈ s.made, x.1.1 < M) : Twin M ok (e.elim (nameOf 3 s) pure) (e.elim (nameOf 4 s) pure) 1 := by
  cases e
  exacts [twin_nameOf s _ h, .ret _]
theorem twin_gAt (e w y) (h : ok → ∀ x ∈ s.made, x.1.1 < M) : Twin M ok (gAt 3 s e w y) (gAt 4 s e w y) 2 :=
  (twin_named s e h).bind (m := 1) fun b => twin_pub (.g (label w) (encode (b :: y)))
theorem ask_cell (f : Fun) : ∃ (z : Cell) (m : z.Ans → f.Ans), (∀ N, Kept N (.inl z)) ∧ s.ask f = m <$> call z := by
  cases f with
  | g w y =>
    simp only [HiddenStore.ask, HiddenStore.own]
    split
    · split
      exacts [⟨.own (2, _), _, kept_own (show (2 : Fin 3) ≠ 1 by decide), rfl⟩, ⟨.dither .., _, fun _ => rfl, rfl⟩,
        ⟨.own (2, _), id, kept_own (show (2 : Fin 3) ≠ 1 by decide), rfl⟩]
    · exact ⟨.pub (.g w y), id, fun _ => rfl, rfl⟩
  | hash y => exact ⟨.pub (.hash y), id, fun _ => rfl, rfl⟩
  | prf a b c => exact ⟨.pub (.prf a b c), id, fun _ => rfl, rfl⟩
def Small (s : HiddenStore G) : Prop := (∀ c, .inl c ∈ s.kems → c < s.cts.length) ∧ (∀ c, .inl c ∈ s.pairs → c < s.cts.length) ∧
  ∀ x ∈ s.made, x.1.1 < s.cts.length
theorem mem_getD {l : List (ℕ ⊕ Bytes)} {n c : ℕ} (e : l.getD n (.inr []) = .inl c) : .inl c ∈ l := by
  rw [List.getD] at e; cases h : l[n]? <;> rw [h] at e <;> cases e
  exact List.mem_of_getElem? h
variable (k : Kit G)
theorem twin_level (x : SecretCall G) : Twin M (Small s ∧ s.cts.length ≤ M) (level k 3 s x) (level k 4 s x) 16 := by
  have p (n) : Small s ∧ s.cts.length ≤ M → ∀ c, s.pairs.getD n (.inr []) = .inl c → c < M :=
    fun o c e => (o.1.2.1 c (mem_getD e)).trans_le o.2
  have q : Small s ∧ s.cts.length ≤ M → ∀ x ∈ s.made, x.1.1 < M := fun o x m => (o.1.2.2 x m).trans_le o.2
  cases x with
  | ask f =>
    obtain ⟨z, m, a, e⟩ := ask_cell s f
    have : ∀ L, level k L s (.ask f) = (·, s) <$> m <$> .ask (.inl z) .ret := fun _ => by
      show cells ((·, s) <$> s.ask f) = _; rw [e]; rfl
    rw [this, this]; exact (((Twin.cell _ a).map _).map _).mono
  | hash y => exact ((twin_pub _).map _).mono
  | hedge | source | seed => exact .ret _
  | nonce => simp only [Name.right_nonce]; exact ((Twin.draw _).map _).map _
  | enc h =>
    cases h
    · simp only [Name.right_enc_host]; split_ifs
      exacts [(Twin.draw _).map _, .ret _]
    · simp only [Name.right_enc_key]; exact (Twin.draw _).map _
  | pair h ct n x y =>
    cases e : s.kems.getD n (.inr [])
    · simp only [Name.right_pair k _ e]; exact .ret _
    · simp only [Name.right_pair_raw k _ e]; exact ((twin_kemAt _ _).bind fun _ => (twin_kemAt _ _).map _).mono
  | outside => exact ((twin_kemAt _ _).map _).mono
  | run n y =>
    cases e : s.pairs.getD n (.inr [])
    · simp only [Name.right_run k _ e]; exact .ret _
    · simp only [Name.right_run_raw k _ e]; exact ((twin_pub _).map _).mono
  | tag n y => exact ((twin_pairAt s _ _ _ (p n)).map _).mono
  | check n y => exact ((twin_pairAt s _ _ _ (p n)).map _).mono
  | onlinePad n y => exact ((twin_pairAt s _ _ _ (p n)).map _).mono
  | commitHash => exact ((twin_gAt s _ _ _ q).map _).mono
  | draws n x =>
    simp only [level]; cases x.input
    exacts [.ret _, ((twin_gAt s _ _ _ q).map _).mono]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input
      exacts [.ret _, ((twin_gAt s _ _ _ q).map _).mono]
    · exact ((twin_pairAt s _ _ _ (p n)).map _).mono
  | dither => exact ((Twin.each fun _ => twin_gAt s _ _ _ q).map _).mono
  | wideMask =>
    rw [Name.right_wide k s (L := 3) (by decide), Name.right_wide k s (L := 4) (by decide)]
    exact (((Twin.draw (n := 0) _).map _).bind (m := 4 * 1) fun key =>
      (Twin.each fun j => twin_pub (.g _ (encode [key, text "wide", le 2 j]))).map _).mono (m := 16)
  | disclose => exact ((twin_named s _ q).map _).mono
theorem small_level (h : Small s) (x : SecretCall G) :
    Leaves (fun r => Small r.2 ∧ r.2.cts.length ≤ s.cts.length + (!Sec.isOra x).toNat) (level k 4 s x) := by
  have same (b : ℕ) : Small s ∧ s.cts.length ≤ s.cts.length + b := ⟨h, Nat.le_add_right ..⟩
  have add {l : List (ℕ ⊕ Bytes)} {e} {N} (a : ∀ c, .inl c ∈ l → c < N) (b : ∀ c, e = .inl c → c < N) : ∀ c, .inl c ∈ l ++ [e] → c < N :=
    fun c m => (List.mem_append.1 m).elim (a c) fun m => b c (List.mem_singleton.1 m).symm
  cases x with
  | ask f => show Leaves _ (cells ((·, s) <$> s.ask f)); rw [cells, Hop.via_map]; exact leaves_map _ fun _ => same _
  | nonce => rw [Name.right_nonce]; exact leaves_map _ fun _ => same _
  | hash | outside | tag | check | onlinePad | commitHash | dither | disclose => exact leaves_map _ fun _ => same _
  | hedge | source | seed => exact same _
  | enc e =>
    cases e
    · rw [Name.right_enc_host]; split_ifs
      · refine leaves_map _ fun _ => ⟨?_, by simp [Sec.isOra]⟩
        simp only [Small, List.length_append, List.length_singleton]
        exact ⟨add (fun c m => (h.1 c m).trans (Nat.lt_succ_self _)) fun c e => Sum.inl.inj e ▸ Nat.lt_succ_self _,
          fun c m => (h.2.1 c m).trans (Nat.lt_succ_self _), fun c m => (h.2.2 c m).trans (Nat.lt_succ_self _)⟩
      · exact same _
    · rw [Name.right_enc_key]; exact leaves_map _ fun _ => ⟨⟨add h.1 nofun, h.2⟩, Nat.le_add_right ..⟩
  | pair e ct n x y =>
    cases u : s.kems.getD n (.inr [])
    · rw [Name.right_pair k _ u, Name.joined]; split_ifs
      · refine ⟨⟨h.1, add h.2.1 fun c v => ?_, h.2.2⟩, Nat.le_add_right ..⟩
        unfold HiddenStore.dec at v
        cases f : s.cts.idxOf? (e, ct) <;> rw [f] at v <;> cases v
        exact (List.idxOf?_eq_some_iff.1 f).1
      · exact ⟨⟨h.1, add h.2.1 fun c v => Sum.inl.inj v ▸ h.1 _ (mem_getD u), h.2.2⟩, Nat.le_add_right ..⟩
    · rw [Name.right_pair_raw k _ u]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨⟨h.1, add h.2.1 nofun, h.2.2⟩, Nat.le_add_right ..⟩
  | run n y =>
    cases u : s.pairs.getD n (.inr [])
    · rw [Name.right_run k _ u]
      exact ⟨⟨h.1, h.2.1, fun x m => (List.mem_append.1 m).elim (h.2.2 x) fun m => List.mem_singleton.1 m ▸ h.2.1 _ (mem_getD u)⟩,
        Nat.le_add_right ..⟩
    · rw [Name.right_run_raw k _ u]; exact leaves_map _ fun _ => same _
  | draws n x =>
    simp only [level]; cases x.input
    exacts [same _, leaves_map _ fun _ => same _]
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    · simp only [level]; cases x.input
      exacts [same _, leaves_map _ fun _ => same _]
    · exact leaves_map _ fun _ => same _
  | wideMask => exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => same _
theorem three_eq : lvl k 3 = mid 0 k := by
  unfold lvl mid; congr 1; funext x σ
  rw [noted, noted, Hop.via_map, (twin_level (M := 0) σ.1 k x).eq]
theorem mid_le (C : Caller G) (hN : Sends Sec.isOra C M) : (mid M k).chance C ≤ (lvl k 4).chance C := by
  refine MoulinMajority.Linking.Hide.on_le_count Sec.isOra M (fun m σ U τ U' => σ = τ ∧ U = U' ∧ Small σ.1 ∧ σ.1.cts.length + m ≤ M)
    (.draw fun x => .ret ⟨rfl, rfl, rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simp⟩) ?_ ?_ hN
  · rintro x m σ U _ _ ⟨rfl, rfl, a, b⟩
    rw [noted, Hop.via_map, via_only (fun _ u => u) ((twin_level σ.1 k x).only ⟨a, by omega⟩)]
    refine .map (((coup_refl _ U).leaves (small_level σ.1 k a x)).mono ?_)
    rintro r U _ _ ⟨⟨u, v⟩, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, u, by dsimp only; omega⟩
  · rintro b m σ U _ _ ⟨rfl, rfl, -⟩; exact le_rfl
theorem boxed_one (z : Cell ⊕ Names) : Law.Calls (onBelow KemSeed.isAsk) (boxed M z) 1 := by
  rcases z with ((_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _) | _ | c | _ <;> try first | trivial | exact calls_one _
  · rw [boxed]; split_ifs <;> exact calls_one _
  · rw [boxed]; split_ifs
    exacts [calls_one _, ⟨Nat.zero_le _, fun _ => calls_one _⟩, calls_one _]
theorem steps : (layer M k).Steps Sec.isOra (onBelow KemSeed.isAsk) (fun _ => True) 16 :=
  ⟨fun _ => spends_of (P := fun _ => True) (fun _ _ => trivial) (leaves_true _), fun x σ _ _ => spends_of (P := fun _ => True)
    (calls_via (k := 1) ((twin_level (M := 0) σ.1 k x).map _).calls fun z => boxed_one z) (leaves_true _), fun _ _ _ => trivial⟩
theorem profile : (layer M k).Profile Sec.isOra KemSeed.isAsk fun n => max n 1 := by
  rintro (f | _) σ h <;> try cases h
  obtain ⟨z, m, a, e⟩ := ask_cell σ.1 f
  refine ⟨m <$> boxed M (.inl z), ?_, fun n => weigh_map _ ?_⟩
  · show (noted k (level k 4) (.ask f) σ).via (boxed M) = _
    unfold noted
    rw [show level k 4 σ.1 (.ask f) = (·, σ.1) <$> m <$> call (Sum.inl z) from by show cells ((·, σ.1) <$> σ.1.ask f) = _; rw [e]; rfl]
    simp only [Hop.via_map, via_call, Functor.map_map]
    exact (Functor.map_map m (·, σ) _).symm
  · rcases z with (_ | _ | ⟨key, w, y⟩) | ⟨κ, c, w, y⟩ | _ <;> try exact ⟨le_max_right .., fun _ => trivial⟩
    · rw [boxed]; split_ifs
      exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
    · have : κ ≠ 1 := by
        rintro rfl
        have := a 0; rw [Kept, upto, if_pos ⟨rfl, Nat.zero_le _⟩] at this; cases this
      rw [boxed, if_neg this]; exact ⟨le_max_right .., fun _ => trivial⟩
end MoulinHelped.Linking.Hpair
namespace MoulinHelped.Linking
open Classical Shared.Games Common Shared.Gauss MoulinHelped.Linking.Hpair
theorem hidePair : HidePair := fun G k C v N n b hv hN hn hb => by
  have card : Fintype.card (Fin N) ≤ b := by rw [Fintype.card_fin]; omega
  have : Nonempty (layer N k).σ := ⟨({ seeds := 0 }, {})⟩
  have near := KemSeed.keys_atop (N := Common.Dig) (may N) (fun _ : Rest => unif Stream) b
    (fun _ => (Finset.card_le_univ _).trans card) (layer N k) (w := 16) (profile k) (steps k) hv hN (n := n) (by omega)
  have dig : (Fintype.card Common.Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  have sq : (Fintype.card (Fin N) : ℝ) ^ 2 / (2 * 2 ^ 512) ≤ (b : ℝ) ^ 2 / 2 ^ 513 := by
    rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' ..]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 card) 2) (by positivity)
  rw [dig, early_mid, late_mid, ← three_eq] at near
  exact (near.mono (le_max_right 0 _) (add_le_add (le_max_right 0 _) sq)).trans
    (add_le_add (Real.sqrt_le_sqrt (add_le_add (mid_le k C hN) le_rfl)) le_rfl)
end MoulinHelped.Linking
