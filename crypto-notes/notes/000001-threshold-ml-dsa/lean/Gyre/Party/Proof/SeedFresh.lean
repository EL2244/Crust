import Gyre.Party.Proof.SeedMark
/-! # Couple: a move reads new places, unless secrets meet -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Member
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids links : Fin p.N → Seed}
  {a : ℕ} {k : Early p a} {st : Drawn.State p} {gh : Ghost} {m : Fin a} {x : Move}

theorem mark_hit {m : ℕ} {l y} (h : Mark ids links k st gh m y) (hl : tagOf l = some y.1) : Hit ids links k l y.2.1.1 ∨
    (y.1 = .key ∨ y.1 = .coin) ∧ y.2.2 = false ∧ ∃ (n : ℕ) (x : Drawn.Proc p), st.procs[n]? = some x ∧ ¬ Waits x.member ∧ Cell x y.2.1.1 := by
  obtain ⟨t, b, u⟩ := y; unfold Hit; rw [hl]
  cases t
  case key => exact .inr ⟨.inl rfl, h⟩
  case coin => exact .inr ⟨.inr rfl, h⟩
  case kem => exact .inl h
  case hedge => obtain ⟨j, -, c, -, e, -⟩ := h; exact .inl ⟨j, by dsimp only; rw [e, List.append_assoc, List.take_left' (by simp)]⟩
  case session => obtain ⟨j, -, e, -⟩ := h; exact .inl ⟨j, e⟩
  all_goals exact .inl h.1
theorem glue_inj {a b c d} (h : glue a b = glue c d) : (a, b) = (c, d) := Prod.ext
  (funext fun i => by simpa [glue] using congrFun h ⟨i, by omega⟩) (funext fun i => by simpa [glue] using congrFun h ⟨32 + i, by omega⟩)
structure Apart (k : Early p a) : Prop where
  v : ∀ {m m'}, (k m).1 = (k m').1 → m = m'
  bs : ∀ {m m'}, bs (k m).2 = bs (k m').2 → m = m'
  hs : ∀ {m m'}, List.ofFn (hsd (k m).2) = List.ofFn (hsd (k m').2) → m = m'
  h : ∀ {m m' u}, u = List.ofFn (k m).1 ∨ u = List.ofFn (hdg (k m).2) → u = List.ofFn (hdg (k m').2) ∨ u = List.ofFn (k m').1 → m = m'
theorem apart_of (h : ¬ Twice ids links k) : Function.Injective links ∧ Apart k := by
  simp only [Twice, not_or, not_not, not_exists, not_and] at h
  have f {m m' : Fin a} {P : Prop} (c : m ≠ m' → ¬ P) (q : P) : m = m' := by_contra fun e => c e q
  refine ⟨h.1, fun e => f (fun c => (h.2.2 _ _ c).1) e, fun e => f (fun c => (h.2.2 _ _ c).2.1) (glue_inj (List.ofFn_injective e)),
    fun e => f (fun c => (h.2.2 _ _ c).2.2.1) (List.ofFn_injective e), ?_⟩
  rintro m m' _ (rfl | rfl) (e | e) <;> have e := List.ofFn_injective e
  · exact (f (fun c => (h.2.2 _ _ c).2.2.2.2) e.symm).symm
  · exact f (fun c => (h.2.2 _ _ c).1) e
  · exact f (fun c => (h.2.2 _ _ c).2.2.2.1) e
  · exact f (fun c => (h.2.2 _ _ c).2.2.2.2) e
section
variable (S : Sound k st gh m) (A : Apart k) (ha : a < 2 ^ 64) {st' : Drawn.State p} {gh' : Ghost}
  (e1 : st' = (apply κ g H E Ends wide ids x st (k m).2).2) (e2 : gh' = ghost st st' gh (k m).2)
include S ha e1 e2
/-- Each process after the move is an old one that has gone on, or a new one. -/
theorem goes : (st.record ≠ none → st'.record ≠ none) ∧ (∀ (n : ℕ) y, st.procs[n]? = some y → ∃ z, st'.procs[n]? = some z ∧ Goes y z ∧
      z.member.calls ≤ y.member.calls + 1 ∧ gh'.getD n ([], []) = gh.getD n ([], [])) ∧ gh'.length = st'.procs.length ∧
    ∀ (n : ℕ) z, st'.procs[n]? = some z → (∃ y, st.procs[n]? = some y) ∨ (n = st.procs.length ∧ (∃ i job, x = .join i job) ∧ Honest p z.party ∧ Fit z.member ∧
      Waits z.member ∧ z.member.calls = 0 ∧ gh'.getD n ([], []) = (bs (k m).2, List.ofFn (hsd (k m).2))) := by
  have fit : ∀ y ∈ st.procs, Fit y.member := fun y h => let ⟨n, h⟩ := List.getElem?_of_mem h; (S.procs n y h).1
  have refl (n y) (h : st.procs[n]? = some y) : Goes y y := ⟨rfl, (S.procs n y h).1, le_rfl, id, fun h => ⟨h, rfl, rfl⟩⟩
  have set {n y z} (h : st.procs[n]? = some y) (e : st'.procs = st.procs.set n z) (G : Goes y z) (c : z.member.calls ≤ y.member.calls + 1) :
      (∀ (n : ℕ) y, st.procs[n]? = some y → ∃ z, st'.procs[n]? = some z ∧ Goes y z ∧ z.member.calls ≤ y.member.calls + 1 ∧
        gh'.getD n ([], []) = gh.getD n ([], [])) ∧ gh'.length = st'.procs.length ∧ ∀ (n : ℕ) z, st'.procs[n]? = some z → ∃ y, st.procs[n]? = some y := by
    have : gh' = gh := e2.trans (ghost_same (by simp [e]))
    refine ⟨fun n' y' h' => ?_, by simp [this, e, S.len], fun n' z h' => ⟨_, List.getElem?_eq_getElem (by simpa [e] using (List.getElem?_eq_some_iff.1 h').1)⟩⟩
    by_cases c' : n = n'
    · subst c'; cases h.symm.trans h'; exact ⟨z, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], G, c, by rw [this]⟩
    · exact ⟨y', by rw [e, List.getElem?_set_ne c', h'], refl _ _ h', Nat.le_succ _, by rw [this]⟩
  obtain ⟨r, -, h⟩ := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x (k m).2 fit
  rw [← e1] at r h; refine ⟨r, ?_⟩
  rcases h with ⟨e, -⟩ | ⟨i, job, y, rfl, -, hi, -, e, h1, h2, h3, h4⟩ | ⟨n, _, _, y, z, -, h, e, G, c, -⟩ | ⟨n, b, y, z, -, -, h, e, G, -⟩
  · have : gh' = gh := e2.trans (ghost_same (by rw [e]))
    exact ⟨fun n y h => ⟨y, e ▸ h, refl n y h, Nat.le_succ _, by rw [this]⟩, by rw [this, e, S.len], fun n z h => .inl ⟨z, e ▸ h⟩⟩
  · have : gh' = gh ++ [(bs (k m).2, List.ofFn (hsd (k m).2))] := e2.trans (if_pos (by simp [e]))
    refine ⟨fun n y h => ?_, by simp [this, e, S.len], fun n z h => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.1 h).1
      exact ⟨y, by rw [e, List.getElem?_append_left lt, h], refl n y h, Nat.le_succ _, by rw [this, List.getD_append _ _ _ _ (S.len ▸ lt)]⟩
    · by_cases lt : n < st.procs.length
      · exact .inl ⟨_, List.getElem?_eq_getElem lt⟩
      · obtain rfl : n = st.procs.length := by have := (List.getElem?_eq_some_iff.1 h).1; simp [e] at this; omega
        obtain rfl := Option.some.inj ((e ▸ List.getElem?_concat_length :).symm.trans h)
        exact .inr ⟨rfl, ⟨_, _, rfl⟩, h1 ▸ hi, h2, h3, h4, by rw [this, ← S.len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl⟩
  · exact (set h e G (c ▸ Nat.le_succ _)).imp id (·.imp id fun f n z h => .inl (f n z h))
  · have := G (by have := (S.procs n y h).2.2.1; omega)
    exact (set h e this.1 this.2.le).imp id (·.imp id fun f n z h => .inl (f n z h))
include A
theorem sound_next : Sound k st' gh' (m + 1) := by
  obtain ⟨-, g1, g2, g3⟩ := goes S ha e1 e2
  have old (n : ℕ) (z : Drawn.Proc p) (h : st'.procs[n]? = some z) : Fit z.member ∧ Honest p z.party ∧ z.member.calls ≤ m.val + 1 ∧
      ∃ j : Fin a, j < m.val + 1 ∧ (j = m → n = st.procs.length) ∧ gh'.getD n ([], []) = (bs (k j).2, List.ofFn (hsd (k j).2)) := by
    rcases g3 n z h with ⟨y, hy⟩ | ⟨b1, -, b2, b3, -, b4, b5⟩
    · obtain ⟨z', hz, G, c, e⟩ := g1 n y hy; cases h.symm.trans hz
      obtain ⟨-, b, d, j, hj, f⟩ := S.procs n y hy
      exact ⟨G.fit, G.party ▸ b, by omega, j, by omega, fun e => by omega, e.trans f⟩
    · exact ⟨b3, b2, by omega, m, by omega, fun _ => b1, b5⟩
  refine ⟨g2, fun n z h => let ⟨a, b, c, j, d, _, e⟩ := old n z h; ⟨a, b, c, j, d, e⟩, fun n n' h h' e => ?_, fun z hz => ?_⟩
  · have new {n n'} (h : n < gh'.length) (h' : n' < gh'.length) (c : ¬ n < gh.length)
        (e : (gh'.getD n ([], [])).1 = (gh'.getD n' ([], [])).1 ∨ (gh'.getD n ([], [])).2 = (gh'.getD n' ([], [])).2) : n = n' := by
      obtain ⟨-, -, -, j', -, f', q'⟩ := old n' _ (List.getElem?_eq_getElem (g2 ▸ h'))
      rcases g3 n _ (List.getElem?_eq_getElem (g2 ▸ h)) with ⟨y, hy⟩ | ⟨b1, -, -, -, -, -, q⟩
      · exact absurd (S.len ▸ (List.getElem?_eq_some_iff.1 hy).1) c
      · rw [q, q'] at e; rw [b1, f' (e.elim A.bs A.hs).symm]
    by_cases c : n < gh.length
    · by_cases c' : n' < gh.length
      · obtain ⟨-, -, -, -, q⟩ := g1 n _ (List.getElem?_eq_getElem (S.len ▸ c))
        obtain ⟨-, -, -, -, q'⟩ := g1 n' _ (List.getElem?_eq_getElem (S.len ▸ c'))
        exact S.apart n n' c c' (q ▸ q' ▸ e)
      · exact (new h' h c' (e.imp .symm .symm)).symm
    · exact new h h' c e
  · have fit : ∀ y ∈ st.procs, Fit y.member := fun y h => let ⟨n, h⟩ := List.getElem?_of_mem h; (S.procs n y h).1
    rcases (apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x (k m).2 fit).2.1 z (e1 ▸ hz) with h | ⟨y, h, e⟩
    · exact S.disk z h
    · obtain ⟨n, h⟩ := List.getElem?_of_mem h; exact e ▸ (S.procs n y h).2.1
theorem mark_keep {y} (h : Mark ids links k st gh m y) : Mark ids links k st' gh' (m + 1) y := by
  obtain ⟨g0, g1, -, g3⟩ := goes S ha e1 e2
  have cell {b} : (∃ (n : ℕ) (x : Drawn.Proc p), st.procs[n]? = some x ∧ ¬ Waits x.member ∧ Cell x b) →
      ∃ (n : ℕ) (x : Drawn.Proc p), st'.procs[n]? = some x ∧ ¬ Waits x.member ∧ Cell x b := fun ⟨n, y, h, w, c⟩ => by
    obtain ⟨z, hz, G, -⟩ := g1 n y h; obtain ⟨d1, d2, d3⟩ := G.dealt w
    exact ⟨n, z, hz, d1, by unfold Cell; rw [d2, d3, G.party]; exact c⟩
  obtain ⟨t, b, u⟩ := y
  cases t
  case kem => exact h
  case link => exact ⟨h.1, g0 h.2⟩
  case key => exact ⟨h.1, cell h.2⟩
  case coin => exact ⟨h.1, cell h.2⟩
  case hedge =>
    obtain ⟨j, hj, c, hc, e, f⟩ := h
    refine ⟨j, by omega, c, hc, e, fun n z hz q => ?_⟩
    rcases g3 n z hz with ⟨y, hy⟩ | ⟨-, -, -, -, -, -, b5⟩
    · obtain ⟨z', hz', G, -, e⟩ := g1 n y hy; cases hz.symm.trans hz'; exact (f n y hy (e ▸ q)).trans G.calls
    · rw [b5] at q; have := A.hs q; omega
  case session =>
    obtain ⟨j, hj, e, f⟩ := h
    refine ⟨j, by omega, e, fun n z hz q => ?_⟩
    rcases g3 n z hz with ⟨y, hy⟩ | ⟨-, -, -, -, -, -, b5⟩
    · obtain ⟨z', hz', G, -, e⟩ := g1 n y hy; cases hz.symm.trans hz'; exact (G.dealt (f n y hy (e ▸ q))).1
    · rw [b5] at q; have := A.bs q; omega
  all_goals exact ⟨h.1, let ⟨j, hj, e⟩ := h.2; ⟨j, by omega, e⟩⟩
omit A e2 in
theorem delivered {n b y} (hx : x = .deliver n b) (hb : ¬ 2 ^ 62 ≤ b.length) (hy : st.procs[n]? = some y) : ∃ z, st'.procs = st.procs.set n z ∧
    st'.procs[n]? = some z ∧ z.party = y.party ∧ z.member.calls = y.member.calls + 1 ∧ (∀ B, opens (base κ g) y.member b = some B → ¬ Waits z.member ∧
      z.member.batch = B ∧ z.wallet.seed = (k m).2 .session ∧ ∀ l, z.wallet.keys l = (k m).2 (.key l) ∧ z.wallet.coins l = (k m).2 (.coin l)) ∧
      (Waits y.member → opens (base κ g) y.member b = none → Waits z.member) := by
  have fit : ∀ y ∈ st.procs, Fit y.member := fun y h => let ⟨n, h⟩ := List.getElem?_of_mem h; (S.procs n y h).1
  obtain ⟨-, -, h⟩ := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x (k m).2 fit
  rw [← e1] at h; subst hx
  rcases h with ⟨-, e⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ | ⟨_, _, _, z, e, -, h, e', G, W, -⟩
  · exact absurd (e n b y rfl hy) hb
  · cases e
  · cases e
  · cases e; cases h.symm.trans hy
    have := G (by have := (S.procs n y h).2.2.1; omega)
    exact ⟨z, e', by rw [e', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], this.1.party, this.2,
      fun B hB => by simpa only [hB] using W (opens_some (digest_len κ g) hB).1, fun w hB => by simpa only [hB] using W w⟩
theorem mark_new {j y} (h : y ∈ place κ g wide ids links x st gh (k m).1 (k m).2 j) : Mark ids links k st' gh' (m + 1) y := by
  have S' := sound_next S A ha e1 e2
  have one {n n' : ℕ} {y z} (h : st.procs[n]? = some y) (h' : st'.procs[n']? = some z)
      (e : (gh'.getD n' ([], [])).1 = (gh.getD n ([], [])).1 ∨ (gh'.getD n' ([], [])).2 = (gh.getD n ([], [])).2) : n' = n := by
    obtain ⟨w, hw, -, -, q⟩ := (goes S ha e1 e2).2.1 n y h
    exact S'.apart _ _ (S'.len ▸ (List.getElem?_eq_some_iff.1 h').1) (S'.len ▸ (List.getElem?_eq_some_iff.1 hw).1) (q ▸ e)
  cases kind_of S h with
  | @sign _ u y hi hh _ =>
    have := sign_parts (κ := κ) (g := g) (ids := ids) (y := y) (h := u) hi (by rcases hh with rfl | rfl <;> exact List.length_ofFn)
    exact ⟨this.1, m, by omega, by rw [this.2]; exact hh.symm⟩
  | link hx hr _ =>
    refine ⟨⟨_, by rw [inp_val (by rw [List.length_append, lk_len, digest_len]; norm_num), lk_val, List.take_left' List.length_ofFn]⟩, ?_⟩
    subst hx e1; simp [apply, hr]
  | @join i _ t _ _ _ _ hi ht o =>
    have : (∃ i', (inp (lk links i ++ List.ofFn (k m).1 ++ t)).1.take 64 = List.ofFn (links i')) ∧
        ∃ j : Fin a, j < m.val + 1 ∧ ((inp (lk links i ++ List.ofFn (k m).1 ++ t)).1.drop 64).take 64 = List.ofFn (k j).1 := by
      rw [inp_val (by simp only [List.length_append, lk_len, ht, List.length_ofFn]; norm_num), List.append_assoc]
      exact ⟨(lk_take hi).imp fun _ h => h _, m, by omega, by rw [List.drop_left' (lk_len ..), List.take_left' List.length_ofFn]⟩
    rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact this
  | first => exact ⟨m, by omega, 0, by norm_num, inp_val (by simp [word_len]), fun _ _ _ _ => Nat.zero_le _⟩
  | hedge hx hb hy =>
    obtain ⟨-, -, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨z, -, hz, -, cz, -⟩ := delivered S ha e1 hx hb hy
    refine ⟨j, by omega, _, Nat.mod_lt _ (by norm_num), by rw [q]; exact inp_val (by simp [word_len]), fun n' z' h' e => ?_⟩
    obtain rfl := one hy h' (.inr (by rw [e, q])); cases hz.symm.trans h'; exact cz ▸ Nat.mod_le _ _
  | session hx hb hy hB =>
    obtain ⟨-, -, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨z, -, hz, -, -, cz, -⟩ := delivered S ha e1 hx hb hy
    refine ⟨j, by omega, ?_, fun n' z' h' e => ?_⟩
    · rw [q, inp_val (by simp only [List.length_append, bs_len, word_len, (opens_some (digest_len κ g) hB).2]; norm_num), List.take_left' (bs_len _)]
    · obtain rfl := one hy h' (.inl (by rw [e, q])); cases hz.symm.trans h'; exact (cz _ hB).1
  | @key n b y B l _ _ hx hb hy hB o =>
    obtain ⟨z, -, hz, pz, -, cz, -⟩ := delivered S ha e1 hx hb hy
    obtain ⟨c1, c2, c3, -⟩ := cz _ hB
    have : Cell z (inp (List.ofFn ((k m).2 .session) ++ (B.sid ++ word y.party) ++ word (l.val + 1))).1 := ⟨l, by
      rw [inp_val (by simp only [List.length_append, List.length_ofFn, word_len, (opens_some (digest_len κ g) hB).2]; norm_num), c2, c3, pz]⟩
    rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, _, z, hz, c1, this⟩
omit S ha e1 e2 A in
theorem cell_inj (hN : p.N ≤ 128) {y z : Drawn.Proc p} (hy : Honest p y.party) (hz : Honest p z.party) (ly : y.member.batch.sid.length = 64)
    (lz : z.member.batch.sid.length = 64) {u u' : Bytes} (e : List.ofFn y.wallet.seed ++ (y.member.batch.sid ++ word y.party) ++ u =
      List.ofFn z.wallet.seed ++ (z.member.batch.sid ++ word z.party) ++ u') : y.party = z.party ∧ y.member.batch.sid = z.member.batch.sid := by
  have := (List.append_inj (List.append_inj (List.append_inj e (by simp only [List.length_append, List.length_ofFn, word_len, ly, lz])).1 (by simp)).2 (ly.trans lz.symm))
  obtain ⟨i, -, hi⟩ := hy; obtain ⟨j, -, hj⟩ := hz
  exact ⟨word_inj (by omega) (by omega) this.2, this.1⟩
theorem not_marked (hN : p.N ≤ 128) (nc : ¬ st'.Clash) {j y} (h : y ∈ place κ g wide ids links x st gh (k m).1 (k m).2 j) :
    ¬ Mark ids links k st gh m y := fun M => by
  cases kind_of S h with
  | @sign _ u y hi hh _ =>
    have := sign_parts (κ := κ) (g := g) (ids := ids) (y := y) (h := u) hi (by rcases hh with rfl | rfl <;> exact List.length_ofFn)
    obtain ⟨-, j, hj, e⟩ := M; rw [this.2] at e; have := A.h hh e; omega
  | link hx hr _ => exact M.2 hr.1
  | @join i _ t _ _ _ _ hi ht o =>
    have : ¬ ∃ j : Fin a, j < m.val ∧ ((inp (lk links i ++ List.ofFn (k m).1 ++ t)).1.drop 64).take 64 = List.ofFn (k j).1 := fun ⟨j, hj, e⟩ => by
      rw [inp_val (by simp only [List.length_append, lk_len, ht, List.length_ofFn]; norm_num), List.append_assoc, List.drop_left' (lk_len ..),
        List.take_left' List.length_ofFn] at e
      have := A.v (List.ofFn_injective e); omega
    rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact this M.2
  | first =>
    obtain ⟨j, hj, c, -, e, -⟩ := M; rw [inp_val (by simp [word_len]), List.append_assoc, List.append_assoc] at e
    have := A.hs (List.append_inj e (by simp)).1; omega
  | hedge hx hb hy =>
    obtain ⟨-, -, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨j', -, c', hc, e, f⟩ := M
    rw [q, inp_val (by simp [word_len]), List.append_assoc, List.append_assoc] at e
    obtain ⟨a1, a2⟩ := List.append_inj e (by simp)
    have := words_inj (Nat.mod_lt _ (by norm_num)) hc a2
    have := f _ _ hy (by rw [q]; exact a1); omega
  | session hx hb hy hB =>
    obtain ⟨-, -, c, j, hj, q⟩ := S.procs _ _ hy
    obtain ⟨j', -, e, f⟩ := M
    rw [q, inp_val (by simp only [List.length_append, bs_len, word_len, (opens_some (digest_len κ g) hB).2]; norm_num), List.take_left' (bs_len _)] at e
    exact f _ _ hy (by rw [q]; exact e) (opens_some (digest_len κ g) hB).1
  | @key n b y B l _ _ hx hb hy hB o =>
    obtain ⟨z, -, hz, pz, -, cz, -⟩ := delivered S ha e1 hx hb hy
    obtain ⟨c1, c2, c3, -⟩ := cz _ hB; have W := opens_some (digest_len κ g) hB
    obtain ⟨n', y', h', w', l', e⟩ : ∃ (n : ℕ) (x : Drawn.Proc p), st.procs[n]? = some x ∧ ¬ Waits x.member ∧
        Cell x (inp (List.ofFn ((k m).2 .session) ++ (B.sid ++ word y.party) ++ word (l.val + 1))).1 := by
      rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact M.2
    obtain ⟨z', hz', G, -⟩ := (goes S ha e1 e2).2.1 n' y' h'; obtain ⟨d1, d2, -⟩ := G.dealt w'
    rw [inp_val (by simp only [List.length_append, List.length_ofFn, word_len, W.2]; norm_num), ← c3, ← c2, ← pz] at e
    have := cell_inj hN (pz ▸ (S.procs _ _ hy).2.1) (S.procs _ _ h').2.1 (c2 ▸ W.2) ((S.procs _ _ h').1.dealt (not_waits.1 w')).2.2 e
    exact nc ⟨n, n', fun e => w' (by subst e; cases hy.symm.trans h'; exact W.1), z, hz, z', hz', this.1.trans G.party.symm,
      not_waits.1 c1, not_waits.1 d1, this.2.trans (d2 ▸ rfl)⟩
end
end Gyre.Party.Seeds
