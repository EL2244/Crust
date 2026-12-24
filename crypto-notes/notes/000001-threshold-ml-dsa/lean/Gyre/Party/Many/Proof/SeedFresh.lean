import Gyre.Party.Many.Proof.SeedMark
/-! # A move reads new places, unless secrets meet -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {K : ℕ} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder} {wide : Bool}
  {ids : Fin p.N → Seed} {links : Fin K → Seed} {v : Vault K} {a : ℕ} {k : Early p a} {st : Drawn.State p} {gh : Ghost} {m : Fin a} {x : Move p}

theorem apart_of (h : ¬ Twice links k) : Function.Injective links ∧ Apart k := by simpa only [Twice, not_or, not_not] using h
section
variable (S : Sound k st gh m) (A : Apart k) (ha : Room x st) {st' : Drawn.State p} {gh' : Ghost}
  (e1 : st' = (apply κ K g H E Ends dec wide ids v x st (k m).2).2) (e2 : gh' = ghost st st' gh (k m).2)
include S ha e1 e2
/-- Each process after the move is an old one that has gone on, or a new one. -/
theorem goes : (∀ (n : ℕ) y, st.procs[n]? = some y → ∃ z, st'.procs[n]? = some z ∧ Goes y z ∧
      (y.member.1.calls ≤ z.member.1.calls ∧ z.member.1.calls ≤ y.member.1.calls + 1) ∧ gh'.getD n ([], []) = gh.getD n ([], [])) ∧ gh'.length = st'.procs.length ∧
    ∀ (n : ℕ) z, st'.procs[n]? = some z → (∃ y, st.procs[n]? = some y) ∨ (n = st.procs.length ∧ Fine z ∧
      Waits z.member.1 ∧ z.member.1.calls = 0 ∧ gh'.getD n ([], []) = (bs (k m).2, List.ofFn (hsd (k m).2))) := by
  have refl (n y) (h : st.procs[n]? = some y) : Goes y y := .refl (S.procs n y h).1
  have set {n y z} (h : st.procs[n]? = some y) (e : st'.procs = st.procs.set n z) (G : Goes y z)
      (c : y.member.1.calls ≤ z.member.1.calls ∧ z.member.1.calls ≤ y.member.1.calls + 1) :
      (∀ (n : ℕ) y, st.procs[n]? = some y → ∃ z, st'.procs[n]? = some z ∧ Goes y z ∧
        (y.member.1.calls ≤ z.member.1.calls ∧ z.member.1.calls ≤ y.member.1.calls + 1) ∧
        gh'.getD n ([], []) = gh.getD n ([], [])) ∧ gh'.length = st'.procs.length ∧ ∀ (n : ℕ) z, st'.procs[n]? = some z → ∃ y, st.procs[n]? = some y := by
    have : gh' = gh := e2.trans (ghost_same (by simp [e]))
    refine ⟨fun n' y' h' => ?_, by simp [this, e, S.len], fun n' z h' => ⟨_, List.getElem?_eq_getElem (by simpa [e] using (List.getElem?_eq_some_iff.1 h').1)⟩⟩
    by_cases c' : n = n'
    · subst c'; cases h.symm.trans h'; exact ⟨z, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], G, c, by rw [this]⟩
    · exact ⟨y', by rw [e, List.getElem?_set_ne c', h'], refl _ _ h', ⟨le_rfl, Nat.le_succ _⟩, by rw [this]⟩
  have h := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := v) x (k m).2 S.fine
  rw [← e1] at h
  rcases h with ⟨e, -⟩ | ⟨_, _, _, y, rfl, e, h2, h3, h4⟩ | ⟨n, _, _, y, z, -, h, e, G, c, -⟩ | ⟨n, b, y, z, hx, -, h, e, G, -⟩
  · have : gh' = gh := e2.trans (ghost_same (by rw [e]))
    exact ⟨fun n y h => ⟨y, e ▸ h, refl n y h, ⟨le_rfl, Nat.le_succ _⟩, by rw [this]⟩, by rw [this, e, S.len], fun n z h => .inl ⟨z, e ▸ h⟩⟩
  · have : gh' = gh ++ [(bs (k m).2, List.ofFn (hsd (k m).2))] := e2.trans (if_pos (by simp [e]))
    refine ⟨fun n y h => ?_, by simp [this, e, S.len], fun n z h => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.1 h).1
      exact ⟨y, by rw [e, List.getElem?_append_left lt, h], refl n y h, ⟨le_rfl, Nat.le_succ _⟩, by rw [this, List.getD_append _ _ _ _ (S.len ▸ lt)]⟩
    · by_cases lt : n < st.procs.length
      · exact .inl ⟨_, List.getElem?_eq_getElem lt⟩
      · obtain rfl : n = st.procs.length := by have := (List.getElem?_eq_some_iff.1 h).1; simp [e] at this; omega
        obtain rfl := Option.some.inj ((e ▸ List.getElem?_concat_length :).symm.trans h)
        exact .inr ⟨rfl, h2, h3, h4, by rw [this, ← S.len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl⟩
  · exact (set h e G (by omega)).imp id (·.imp id fun f n z h => .inl (f n z h))
  · have := ha n b y hx h
    exact (set h e G.1 (by omega)).imp id (·.imp id fun f n z h => .inl (f n z h))
include A
theorem sound_next : Sound k st' gh' (m + 1) := by
  obtain ⟨g1, g2, g3⟩ := goes S ha e1 e2
  have old (n : ℕ) (z : Pr p) (h : st'.procs[n]? = some z) : Fine z ∧ z.member.1.calls ≤ m.val + 1 ∧
      ∃ j : Fin a, j < m.val + 1 ∧ (j = m → n = st.procs.length) ∧ gh'.getD n ([], []) = (bs (k j).2, List.ofFn (hsd (k j).2)) := by
    rcases g3 n z h with ⟨y, hy⟩ | ⟨b1, b3, -, b4, b5⟩
    · obtain ⟨z', hz, G, c, e⟩ := g1 n y hy; cases h.symm.trans hz
      obtain ⟨-, d, j, hj, f⟩ := S.procs n y hy
      exact ⟨G.fine, by omega, j, by omega, fun e => by omega, e.trans f⟩
    · exact ⟨b3, by omega, m, by omega, fun _ => b1, b5⟩
  refine ⟨g2, fun n z h => let ⟨a, c, j, d, _, e⟩ := old n z h; ⟨a, c, j, d, e⟩, fun n n' h h' e => ?_⟩
  have new {n n'} (h : n < gh'.length) (h' : n' < gh'.length) (c : ¬ n < gh.length)
      (e : (gh'.getD n ([], [])).1 = (gh'.getD n' ([], [])).1 ∨ (gh'.getD n ([], [])).2 = (gh'.getD n' ([], [])).2) : n = n' := by
    obtain ⟨-, -, j', -, f', q'⟩ := old n' _ (List.getElem?_eq_getElem (g2 ▸ h'))
    rcases g3 n _ (List.getElem?_eq_getElem (g2 ▸ h)) with ⟨y, hy⟩ | ⟨b1, -, -, -, q⟩
    · exact absurd (S.len ▸ (List.getElem?_eq_some_iff.1 hy).1) c
    · rw [q, q'] at e; rw [b1, f' (e.elim A.bs A.hs).symm]
  by_cases c : n < gh.length
  · by_cases c' : n' < gh.length
    · obtain ⟨-, -, -, -, q⟩ := g1 n _ (List.getElem?_eq_getElem (S.len ▸ c))
      obtain ⟨-, -, -, -, q'⟩ := g1 n' _ (List.getElem?_eq_getElem (S.len ▸ c'))
      exact S.apart n n' c c' (q ▸ q' ▸ e)
    · exact (new h' h c' (e.imp .symm .symm)).symm
  · exact new h h' c e
theorem mark_keep {y} (h : Mark k st gh m y) : Mark k st' gh' (m + 1) y := by
  obtain ⟨g1, -, g3⟩ := goes S ha e1 e2
  have cell {b} : (∃ (n : ℕ) (x : Pr p), st.procs[n]? = some x ∧ ¬ Waits x.member.1 ∧ Cell x b) →
      ∃ (n : ℕ) (x : Pr p), st'.procs[n]? = some x ∧ ¬ Waits x.member.1 ∧ Cell x b := fun ⟨n, y, h, w, c⟩ => by
    obtain ⟨z, hz, G, -⟩ := g1 n y h; obtain ⟨d1, d2, d3⟩ := G.dealt w
    exact ⟨n, z, hz, d1, by unfold Cell; rw [d2, d3, G.me]; exact c⟩
  obtain ⟨t, b, u⟩ := y
  cases t
  case kem | link => exact h
  case key | coin => exact ⟨h.1, cell h.2⟩
  case hedge =>
    obtain ⟨j, hj, c, hc, e, f⟩ := h
    refine ⟨j, by omega, c, hc, e, fun n z hz q => ?_⟩
    rcases g3 n z hz with ⟨y, hy⟩ | ⟨-, -, -, -, b5⟩
    · obtain ⟨z', hz', -, c, e⟩ := g1 n y hy; cases hz.symm.trans hz'; exact (f n y hy (e ▸ q)).trans c.1
    · rw [b5] at q; have := A.hs q; omega
  case session =>
    obtain ⟨j, hj, e, f⟩ := h
    refine ⟨j, by omega, e, fun n z hz q => ?_⟩
    rcases g3 n z hz with ⟨y, hy⟩ | ⟨-, -, -, -, b5⟩
    · obtain ⟨z', hz', G, -, e⟩ := g1 n y hy; cases hz.symm.trans hz'; exact (G.dealt (f n y hy (e ▸ q))).1
    · rw [b5] at q; have := A.bs q; omega
  all_goals exact let ⟨j, hj, e⟩ := h; ⟨j, by omega, e⟩
omit A e2 in
theorem delivered {n b y} (hx : x = .deliver n b) (hb : ¬ Shut st b) (hy : st.procs[n]? = some y) : ∃ z, st'.procs = st.procs.set n z ∧
    st'.procs[n]? = some z ∧ Goes y z ∧ z.member.1.calls = y.member.1.calls + 1 ∧ (∀ B, opens (base κ g) y.member.1 b = some B → ¬ Waits z.member.1 ∧
      z.member.1.batch = B ∧ z.member.2.seed = (k m).2 .session ∧ ∀ l, z.member.2.keys l = (k m).2 (.key l) ∧ z.member.2.coins l = (k m).2 (.coin l)) ∧
      (Waits y.member.1 → opens (base κ g) y.member.1 b = none → Waits z.member.1) := by
  have h := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (dec := dec) (wide := wide) (ids := ids) (v := v) x (k m).2 S.fine
  rw [← e1] at h; subst hx
  rcases h with ⟨-, e⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, z, e, -, h, e', G, W, -⟩
  · exact absurd (e n b y rfl hy) hb
  · cases e
  · cases e
  · cases e; cases h.symm.trans hy
    exact ⟨z, e', by rw [e', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], G.1, G.2.trans (Nat.mod_eq_of_lt (ha n b y rfl h)),
      fun B hB => by simpa only [hB] using W (opens_some (digest_len κ g) hB).1, fun w hB => by simpa only [hB] using W w⟩
theorem mark_new {j y} (h : y ∈ place κ K g wide ids links x st gh (k m).1 (k m).2 j) : Mark k st' gh' (m + 1) y := by
  have S' := sound_next S A ha e1 e2
  have one {n n' : ℕ} {y z} (h : st.procs[n]? = some y) (h' : st'.procs[n']? = some z)
      (e : (gh'.getD n' ([], [])).1 = (gh.getD n ([], [])).1 ∨ (gh'.getD n' ([], [])).2 = (gh.getD n ([], [])).2) : n' = n := by
    obtain ⟨w, hw, -, -, q⟩ := (goes S ha e1 e2).1 n y h
    exact S'.apart _ _ (S'.len ▸ (List.getElem?_eq_some_iff.1 h').1) (S'.len ▸ (List.getElem?_eq_some_iff.1 hw).1) (q ▸ e)
  cases kind_of h with
  | sign hh _ => exact ⟨m, by omega, by rw [sign_part (by rcases hh with rfl | rfl <;> exact List.length_ofFn)]; exact hh.symm⟩
  | join _ _ ht o => rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨m, by omega, (join_part ht).2⟩
  | first => exact ⟨m, by omega, 0, by norm_num, inp_val (by simp [word_len]), fun _ _ _ _ => Nat.zero_le _⟩
  | hedge hx hb hy =>
    obtain ⟨-, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨z, -, hz, -, cz, -⟩ := delivered S ha e1 hx hb hy
    refine ⟨j, by omega, _, Nat.mod_lt _ (by norm_num), by rw [q]; exact inp_val (by simp [word_len]), fun n' z' h' e => ?_⟩
    obtain rfl := one hy h' (.inr (by rw [e, q])); cases hz.symm.trans h'; exact cz ▸ Nat.mod_le _ _
  | session hx hb hy hB =>
    obtain ⟨-, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨z, -, hz, -, -, cz, -⟩ := delivered S ha e1 hx hb hy
    refine ⟨j, by omega, ?_, fun n' z' h' e => ?_⟩
    · rw [q, inp_val (by simp only [List.length_append, bs_len, word_len, (opens_some (digest_len κ g) hB).2]; norm_num), List.take_left' (bs_len _)]
    · obtain rfl := one hy h' (.inl (by rw [e, q])); cases hz.symm.trans h'; exact (cz _ hB).1
  | @key n b y B l i _ _ hx hb hy hB _ o =>
    obtain ⟨z, -, hz, G, -, cz, -⟩ := delivered S ha e1 hx hb hy
    obtain ⟨c1, c2, c3, -⟩ := cz _ hB
    have : Cell z (inp (List.ofFn ((k m).2 .session) ++ (B.sid ++ word y.member.1.me) ++ word i)).1 := ⟨i, by
      rw [inp_val (by simp only [List.length_append, List.length_ofFn, word_len, (opens_some (digest_len κ g) hB).2]; norm_num), c2, c3, G.me]⟩
    rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, _, z, hz, c1, this⟩
omit S ha e1 e2 A in
theorem cell_inj {y z : Pr p} (hy : y.member.1.me ≤ 128) (hz : z.member.1.me ≤ 128) (ly : y.member.1.batch.sid.length = 64)
    (lz : z.member.1.batch.sid.length = 64) {u u' : Bytes} (e : List.ofFn y.member.2.seed ++ (y.member.1.batch.sid ++ word y.member.1.me) ++ u =
      List.ofFn z.member.2.seed ++ (z.member.1.batch.sid ++ word z.member.1.me) ++ u') :
    y.member.1.me = z.member.1.me ∧ y.member.1.batch.sid = z.member.1.batch.sid := by
  have := (List.append_inj (List.append_inj (List.append_inj e (by simp only [List.length_append, List.length_ofFn, word_len, ly, lz])).1 (by simp)).2 (ly.trans lz.symm))
  exact ⟨word_inj (by omega) (by omega) this.2, this.1⟩
theorem not_marked (nc : ¬ Drawn.Clash st') {j y} (h : y ∈ place κ K g wide ids links x st gh (k m).1 (k m).2 j) : ¬ Mark k st gh m y := fun M => by
  cases kind_of h with
  | sign hh _ =>
    obtain ⟨j, hj, e⟩ := M; rw [sign_part (by rcases hh with rfl | rfl <;> exact List.length_ofFn)] at e; have := A.h hh e; omega
  | join _ _ ht o =>
    rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> obtain ⟨j, hj, e⟩ := M <;> rw [(join_part ht).2] at e <;>
      have := A.v (List.ofFn_injective e) <;> omega
  | first =>
    obtain ⟨j, hj, c, -, e, -⟩ := M; rw [inp_val (by simp [word_len]), List.append_assoc, List.append_assoc] at e
    have := A.hs (List.append_inj e (by simp)).1; omega
  | hedge hx hb hy =>
    obtain ⟨-, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨j', -, c', hc, e, f⟩ := M
    rw [q, inp_val (by simp [word_len]), List.append_assoc, List.append_assoc] at e
    obtain ⟨a1, a2⟩ := List.append_inj e (by simp)
    have := words_inj (Nat.mod_lt _ (by norm_num)) hc a2
    have := f _ _ hy (by rw [q]; exact a1); have := ha _ _ _ hx hy; omega
  | session hx hb hy hB =>
    obtain ⟨-, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨j', -, e, f⟩ := M
    rw [q, inp_val (by simp only [List.length_append, bs_len, word_len, (opens_some (digest_len κ g) hB).2]; norm_num), List.take_left' (bs_len _)] at e
    exact f _ _ hy (by rw [q]; exact e) (opens_some (digest_len κ g) hB).1
  | @key n b y B l i _ _ hx hb hy hB _ o =>
    obtain ⟨z, -, hz, Gz, -, cz, -⟩ := delivered S ha e1 hx hb hy
    obtain ⟨c1, c2, c3, -⟩ := cz _ hB; have W := opens_some (digest_len κ g) hB
    obtain ⟨n', y', h', w', l', e⟩ : ∃ (n : ℕ) (x : Pr p), st.procs[n]? = some x ∧ ¬ Waits x.member.1 ∧
        Cell x (inp (List.ofFn ((k m).2 .session) ++ (B.sid ++ word y.member.1.me) ++ word i)).1 := by
      rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact M.2
    obtain ⟨z', hz', G, -⟩ := (goes S ha e1 e2).1 n' y' h'; obtain ⟨d1, d2, -⟩ := G.dealt w'
    rw [inp_val (by simp only [List.length_append, List.length_ofFn, word_len, W.2]; norm_num), ← c3, ← c2, ← Gz.me] at e
    have := cell_inj Gz.fine.me (S.procs _ _ h').1.me (c2 ▸ W.2) ((S.procs _ _ h').1.fit.dealt (not_waits.1 w')).2.2 e
    exact nc ⟨n, n', fun e => w' (by subst e; cases hy.symm.trans h'; exact W.1), z, hz, z', hz', this.1.trans G.me.symm,
      not_waits.1 c1, not_waits.1 d1, this.2.trans (d2 ▸ rfl)⟩
end
end Gyre.Party.Many.Seeds
