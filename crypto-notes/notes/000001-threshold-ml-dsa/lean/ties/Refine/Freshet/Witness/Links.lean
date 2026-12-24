import Refine.Freshet.Proof.Links.Counts
/-! # The premises on links can be met, and the vault can be broken -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}

/-- Keys, ciphertexts and hashes that show their input. -/
def showing : Oracles := { (⟨⟨⟨fun _ x i => x[i]!, fun _ _ => (0, 0), fun _ => default, fun _ => 0, fun _ o => some (.ofFn o ++ zeros 2560, []), fun _ _ _ _ => none,
  fun _ _ _ _ => false, 0⟩, fun _ _ _ _ => 0, fun _ => zeros 1568, fun _ => true, fun _ c => some (.ofFn (fix 32 c) ++ zeros 1536, .ofFn (fix 32 c)),
  fun _ c => .ofFn (fix 32 c)⟩, fun _ _ => 0⟩ : Oracles) with }
omit [Lock] in
theorem mass {P : Key → Prop} (x : Bytes) (h : ∀ k, P k → x = .ofFn k) : Env.closed.Pr (P <$> sample (unif Key)) ≤ 1 / 2 ^ 256 := by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_map, Env.law_sample, ← mean_ind_true, mean_map, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  exact (mean_ind_mono _ fun k _ => h k).trans (Hid.bytes_mass (n := 32) x [])
omit [Lock] in
theorem sure {α : Type} {p : Play α} {P : α → Prop} : (Leaves P p → Env.closed.Pr (P <$> p) = 1) ∧ (Leaves (¬ P ·) p → Env.closed.Pr (P <$> p) = 0) := by
  have e : Env.closed.Pr (P <$> p) = (mean (Common.fixed (fun _ => ()) p) fun a => ind (P a)).toReal := by
    rw [← ENNReal.toReal_ofReal (Env.pr_nonneg _ _), closed_pr, Fix.map, mean_map]
  rw [e]
  exact ⟨fun h => by rw [mean_congr _ fun a c => ind_pos (Keyed.fixed_leaves _ h a c), mean_const]; rfl,
    fun h => by rw [mean_congr _ fun a c => ind_neg (Keyed.fixed_leaves _ h a c), mean_const]; rfl⟩
omit [Lock] in
theorem linksMet : LinksMet := by
  refine ⟨fun Y A q n u h i => ⟨(h i).2.1.of_le fun x c => (by cases x <;> first | rfl | cases c), (h i).2.1.of_le fun x c => (by cases x <;> first | rfl | cases c)⟩,
    showing, ⟨⟨fun _ => List.length_replicate, ?_, fun _ _ => List.length_ofFn, ?_, ?_, nofun, nofun, nofun⟩, fun _ _ => by norm_num [showing]⟩, ?_, fun x => mass (x.take 32) ?_,
    fun _ x => mass x ?_⟩
  · rintro _ _ _ ⟨⟩; exact ⟨by simp only [List.length_append, List.length_ofFn, zeros, List.length_replicate], List.length_ofFn⟩
  · rintro _ _ _ ⟨⟩; exact ⟨by simp only [List.length_append, List.length_ofFn, zeros, List.length_replicate, le_refl], Nat.zero_le _⟩
  · rintro _ _ ⟨⟩; exact ⟨by simp only [List.length_append, List.length_ofFn, zeros, List.length_replicate], nofun⟩
  · refine (congrArg _ (id_map _).symm).trans (sure.2 fun s c => ?_)
    rintro ⟨_, ⟨⟩, h⟩
    refine h (congrArg List.ofFn (funext fun i => ?_))
    generalize fix 32 (List.ofFn c) = u
    rw [fix, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_ofFn]; exact i.isLt), List.getElem?_ofFn, dif_pos i.isLt]; rfl
  · rintro k ⟨_, ⟨⟩, rfl⟩
    refine List.ext_getElem (by simp only [keyDig, List.length_take, Echo.dig_length, List.length_ofFn]; rfl) fun i h1 h2 => ?_
    simp only [keyDig, bytesG, Nilas.first, showing, List.getElem_take, List.getElem_ofFn]
    rw [getElem!_pos _ _ (by rw [List.length_append]; omega), List.getElem_append_left h2, List.getElem_ofFn]
  · rintro k ⟨_, ⟨⟩, rfl⟩; rw [fix_ofFn]
theorem repeats_calls {κ l c o} {p : Move Y → Bool} : ∀ n m, (repeats (Y := Y) (.ask κ l c) o n).Calls p m ↔ (p (.ask κ l c)).toNat * n ≤ m
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | n + 1, m => by
    have ih := repeats_calls (κ := κ) (l := l) (c := c) (o := o) (p := p) n (m - (p (.ask κ l c)).toNat)
    rw [Nat.mul_succ]
    exact ⟨fun h => by have := ih.1 (h.2 (none, none)); have := h.1; omega, fun h => ⟨by omega, fun _ => ih.2 (by omega)⟩⟩
theorem repeats_names {κ : Fin Y.U} {l c o} : ∀ n (S : Finset (Fin Y.U)), S ⊆ {κ} → NamesAtMost Move.session 1 (repeats (Y := Y) (.ask κ l c) o n) S
  | 0, _, _ => trivial
  | n + 1, S, h => by
    have sub : S ∪ (Move.session (.ask κ l c)).toFinset ⊆ {κ} := Finset.union_subset h (by cases c <;> simp [Move.session])
    exact ⟨(Finset.card_le_card sub).trans (Finset.card_singleton κ).le, fun _ => repeats_names n _ sub⟩
omit [Lock] in
theorem repeated : Repeats := by
  refine ⟨fun Y κ l c o n D S => ⟨fun _ => ⟨(repeats_calls ..).2 (by simp [Move.isPoint]), (repeats_calls ..).2 (by simp [Move.isSent]), (repeats_calls ..).2 (by simp [Move.isGuess])⟩,
    fun _ => repeats_names n _ (Finset.empty_subset _), fun h => ?_⟩, by norm_num, fun D h0 h1 => ?_⟩
  · obtain ⟨a, b⟩ := h (Classical.arbitrary _, fun _ => [])
    refine ⟨?_, ?_⟩
    · rintro rfl; simpa [Move.draws] using (repeats_calls ..).1 a
    · rintro p rfl; simpa [Move.deals] using (repeats_calls ..).1 b
  · have lo : 0 ≤ D ^ 2 * (1 / 2 ^ 245 : ℝ) := by positivity
    have hi : D ^ 2 * (1 / 2 ^ 245 : ℝ) ≤ (2 ^ 64) ^ 2 * (1 / 2 ^ 245) := by gcongr
    exact ⟨lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_left lo), lt_of_le_of_lt (add_le_add hi le_rfl) (by norm_num)⟩
omit [Lock] in
theorem vaultBreaks : VaultBreaks := by
  refine fun Y => ⟨fun k hk => sure.1 fun _ _ => .inl (.inr ⟨k, by simp [hk, Vault.start], k, by simp [hk], rfl⟩), fun κ l hl m hm x good => ?_⟩
  have run (P : Vault Y → Prop) (h : ∀ v : Vault Y, ∀ z, v.key (κ, l, m) = some z → v.tagged = [] → ¬ v.Broken → P { v with faked := v.faked ∨ x = echoTag Y.O z [] }) :
      Leaves (fun r => P r.2) ((offers κ l m x).serve opened .start) := by
    have step (v : Vault Y) (a : (v.seeds κ l).isSome) (b : (v.seeds κ m).isSome) (c : v.sent κ l = none) (d : v.tagged = []) (t : v.tried = []) (e : ¬ v.Broken) :
        Leaves (fun r => P r.2) ((use (.send κ l [] fun j => if j = m then some [] else none) >>= fun _ => discard (use (.test (κ, l, m) false [] x))).serve opened v) := by
      simp only [use, serve_seq, serve_call, opened, vault, if_neg (show ¬ (l ∈ Y.C ∨ v.seeds κ l = none ∨ (v.sent κ l).isSome) by simp [hl, c, Option.isSome_iff_ne_none.1 a])]
      intro cs
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 b
      obtain ⟨z, hz, dec⟩ := good (Y.O.kemKey (s l)) (.ofFn (cs m))
      have w : v.wraps κ l (fun j => if j = m then some [] else none) cs m = some z := by simp only [Vault.wraps, if_true, Option.bind_some, if_neg hm, hs, Option.map_some, Option.elim_some]; exact hz
      have key : (v.sends κ l [] (fun j => if j = m then some [] else none) (v.wraps κ l (fun j => if j = m then some [] else none) cs)).key (κ, l, m) = some (link Y.O [] (l + 1) (m + 1) z.2) := by
        rw [key_sends, if_pos rfl, if_neg hm, w]; rfl
      have := h _ _ key d (by
        rintro (q | q | (q | ⟨j, _, a, s', hs', z', hz', q⟩) | (q | ⟨_, _, _, _, q, _⟩) | q)
        exacts [e (.inl q), e (.inr (.inl q)), e (.inr (.inr (.inl q))), by
          obtain rfl : j = m := by by_contra n; simp [n] at a
          cases w.symm.trans hz'; exact q (dec _), e (.inr (.inr (.inr (.inl q)))), (by rw [t] at q; cases q), e (.inr (.inr (.inr (.inr q))))])
      show P _
      simpa only [key, Option.mem_def, Option.some.injEq, exists_eq_left', tagOf, Bool.false_eq_true, if_false, show (v.sends ..).tagged = [] from d, List.not_mem_nil,
        not_false_eq_true, and_true] using this
    simp only [offers, use, serve_seq, serve_call, opened, vault, Vault.start, Option.isSome_none, Bool.false_eq_true, if_false]
    intro d
    show Leaves _ (ite _ _ _ >>= _)
    split
    · exact step _ (by simp) ‹_› rfl rfl rfl (by simp [Vault.Broken])
    · rename_i c
      exact fun d' => step _ (by
        have : l ≠ m := fun e => c (by simp [e])
        simp [this]) (by simp) rfl rfl rfl (by simp [Vault.Broken])
  exact ⟨fun h => sure.1 (run _ fun v z _ _ _ => .inr (.inr (.inr (.inr (.inr (h z).symm))))), fun h => sure.2 (run (¬ ·.Broken) fun v z _ _ b c =>
    b (c.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun c => c.resolve_right fun c => h z c.symm)))))⟩

end Refine.Freshet.Whole.Links
