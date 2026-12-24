import ExactSeeds.Robust.Proof.Join.AccountsSides
/-! In the game with simulated accounts a foul needs two summaries with one digest, or two batches of a party with one last digest. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting Veiling veil)
open Engine (cells Capped)
open Robust.Proof.Acc (noteProof noteAnswer proof_self proof_ne answer_self answer_ne claim_straight claim_sound claim_small)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {μ : G.Streams} {st st' : J.State}
  {w w' : Low J} {L : J.accounts.Log} {T T' : Tb J} {z : J.Tables} {j l : G.H} {g sm : G.Dg} {y : J.Summary} {items : G.Items ℕ}
/-- The table keeps its answers. -/
def Grows (T T' : Tb J) : Prop := ∀ z v, T z = some v → T' z = some v
theorem ro_grows {x r} (hr : r ∈ (ro J.laws x T).support) : Grows T r.2 ∧ r.2 x = some r.1 := by
  obtain ⟨e, k⟩ := mem_ro _ hr
  have self : r.2 x = some r.1 := e ▸ @update_self _ _ (_) _ _ _
  refine ⟨fun x' v q => ?_, self⟩
  by_cases c : x' = x
  · subst c; rw [self, k v q]
  · rw [e]; exact (@update_of_ne _ _ (_) _ _ c _ _).trans q
theorem law_grows {α : Type} (p : J.Code α) (w : Low J) : ∀ r ∈ (lawWith (low J) p w).support, Grows w.2 r.2.2 :=
  lawWith_inv (h := low J) (Inv := fun u => Grows w.2 u.2) (fun x u i r hr => by
    rcases x with (c | _) | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact i
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact i
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact fun z v q => (ro_grows hv).1 z v (i z v q)) p fun _ _ => id

variable (a s μ st z L T) in
/-- The log of accounts agrees with the notes and the table. -/
structure Logged : Prop where
  first : ∀ j sm Y, L.first j sm = some Y → ∃ y : J.Summary, T (.inr (.summary y)) = some sm ∧ st.known ≠ none ∧ Y = marks a s μ st z y sm
  signed : ∀ j sm, (st.party j).notes.signed sm → ∃ g S h t y, L.proved j g = some (S, h, some t) ∧ T (.inr (.summary y)) = some sm ∧
    st.known ≠ none ∧ ∀ v l c, Checks.delta S t c (Accounting.masked (G := J.accounts) v j g S l (h l) c) =
      y.Δ c (holds a s μ st z v l, cells (mixed (tab μ v 0) st) l c)
  fresh : ∀ j g, (st.party j).notes.proved g = none → L.proved j g = none
  foul : L.foul → Clash T
theorem Logged.mono {z'} (k : Logged a s μ st L T z) (e : st.known ≠ none → st'.known = st.known ∧ z' = z)
    (n : ∀ i, (st'.party i).notes.proved = (st.party i).notes.proved ∧ (st'.party i).notes.signed = (st.party i).notes.signed)
    (b : Grows T T') : Logged a s μ st' L T' z' where
  first j sm Y q := by
    obtain ⟨y, e₁, c, rfl⟩ := k.first j sm Y q
    obtain ⟨e₂, rfl⟩ := e c
    exact ⟨y, b _ _ e₁, e₂ ▸ c, by unfold marks holds veiled mixed State.key; rw [e₂]⟩
  signed j sm q := by
    obtain ⟨g, S, h, t, y, e₁, e₂, c, e₃⟩ := k.signed j sm ((n j).2 ▸ q)
    obtain ⟨e₄, rfl⟩ := e c
    exact ⟨g, S, h, t, y, e₁, b _ _ e₂, e₄ ▸ c, fun v l c => by rw [e₃]; unfold holds mixed State.key; rw [e₄]⟩
  fresh j g q := k.fresh j g ((n j).1 ▸ q)
  foul f := let ⟨y, y', g, c, p, q⟩ := k.foul f; ⟨y, y', g, c, b _ _ p, b _ _ q⟩
theorem Logged.grow (k : Logged a s μ st L T z) (b : Grows T T') : Logged a s μ st L T' z := k.mono (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) b

theorem noted_self (p d) : ((noted st j p d).party j).notes = { (st.party j).notes with proved := p, signed := d } := by
  simp only [noted, State.put, update_self]
theorem noted_ne {i} (c : i ≠ j) (p d) : (noted st j p d).party i = st.party i := by simp only [noted, State.put, update_of_ne c]

/-! ## Accounts and answers keep the promises -/

/-- What a prover's memory gives. -/
structure Ready (fits : G.Fits) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (μ : G.Streams) (st : J.State) (z : J.Tables) (j : G.H) : Prop where
  honest : j ∉ G.corrupt
  known : st.known ≠ none
  store : st.store a s (reads μ) j = unfold (st.party j).books (holds a s μ st z 0 j)
  trail : ∀ y ∈ (st.party j).notes.trail, (runs H a s fits).Grown y.u ∧
    Robust.Proof.Acc.Carries (X := runs H a s fits) j (st.store a s (reads μ) j) y
/-- The statement of the prover. -/
abbrev said (a : Rho × Mat) (s : Pair) (st : J.State) (j : G.H) (items : G.Items ℕ) : G.accounts.Statement :=
  (mem (ρ := noRule) (st.party j).books (st.party j).notes).claim a.2 (image a.2 s) j items
theorem prove_fair {fits} (h : Ready fits H a s μ st z j) (k : Logged a s μ st L T z)
    (c : Gives (a, image a.2 s) (st.party j).books (st.party j).notes j items) (n : (st.party j).notes.proved g = none) :
    ¬ L.Fouls (.prove j g (pulled (st.party j).books (said a s st j items)) (hands a s μ st z j g (said a s st j items))) := by
  rintro (q | q | q)
  · exact h.honest q
  · exact q (k.fresh j g n)
  · refine q ⟨valid_pull c.2.2.1, straight_pull (claim_straight (X := runs H a s fits) (fun y hy => (h.trail y hy).1) c.2.1),
      depth_pull.trans_le c.2.2.2.1, ?_, fun r => ⟨(List.length_map _).trans_le (c.2.2.2.2 r), hands_fit fits r, ?_⟩⟩
    · rw [sound_pull, part_pull]
      exact claim_sound (X := runs H a s fits) (fun y hy => (h.trail y hy).2) c.2.1 fun _ => h.store.symm
    · rw [part_pull]
      exact claim_small (X := runs H a s fits) fun _ => hands_small (a := a) (s := s) (z := z)
theorem answer_fair (fit : J.Fits a.2) (fits : G.Fits) (k : Logged a s μ st L T w.tables) (kn : st.known ≠ none) (kn' : w.1.1.2.known ≠ none)
    (o : l ∉ G.corrupt) (ad : y.Admitted) (e : T (.inr (.summary y)) = some sm) (sg : y.j ∈ G.corrupt ∨ (st.party y.j).notes.signed sm)
    (n : ¬ Clash T) : ¬ L.Fouls (.answer y.j sm l (marks a s μ st w.tables y sm)) := by
  have one {y'} (e' : T (.inr (.summary y')) = some sm) : y' = y := by_contra fun c => n ⟨y', y, sm, c, e', e⟩
  obtain ⟨k₁, e₁⟩ := Option.ne_none_iff_exists'.1 kn
  obtain ⟨k₂, e₂⟩ := Option.ne_none_iff_exists'.1 kn'
  rintro (c | ⟨Y, c, c'⟩ | c)
  · exact o c
  · obtain ⟨y', e', -, rfl⟩ := k.first _ _ _ c
    exact c' (by rw [one e'])
  · split_ifs at c with p
    · obtain ⟨v, ⟨c, q⟩ | ⟨i, hi, q⟩⟩ := c
      exacts [q (marks_lies fits ad c), q ((marks_corrupt fit fits e₁ e₂ hi).trans (marks_corrupt fit fits e₁ e₂ hi).symm)]
    · obtain ⟨g, S, h, t, y', e₃, e₄, -, e₅⟩ := k.signed _ _ (sg.resolve_left p)
      exact c ⟨g, S, h, t, e₃, veiled μ st y.j sm, veiled_shares, fun v l c => by rw [e₅, one e₄]; rfl⟩
theorem Logged.proof {fits} (h : Ready fits H a s μ st z j) (k : Logged a s μ st L T z)
    (c : Gives (a, image a.2 s) (st.party j).books (st.party j).notes j items) (n : (st.party j).notes.proved g = none) (v) :
    Logged a s μ (noted st j (update (st.party j).notes.proved g (some v)) (st.party j).notes.signed)
      (noteProof L j g (pulled (st.party j).books (said a s st j items)) (hands a s μ st z j g (said a s st j items)) v) T z where
  first := k.first
  signed i sm e := by
    have e' : (st.party i).notes.signed sm := by
      by_cases q : i = j
      · subst q; rwa [noted_self] at e
      · rwa [noted_ne q] at e
    obtain ⟨g', S, w, t, y, e₁, r⟩ := k.signed i sm e'
    refine ⟨g', S, w, t, y, (proof_ne ?_).trans e₁, r⟩
    rintro ⟨rfl, rfl⟩
    rw [k.fresh _ _ n] at e₁
    cases e₁
  fresh i g' e := by
    by_cases q : i = j
    · subst q
      rw [noted_self] at e
      have ne : g' ≠ g := by rintro rfl; simp at e
      exact (proof_ne fun c => ne c.2).trans (k.fresh i g' (by simpa [ne] using e))
    · exact (proof_ne fun c => q c.1).trans (k.fresh i g' (by rwa [noted_ne q] at e))
  foul f := f.elim k.foul fun f => (prove_fair h k c n f).elim
theorem Logged.sign {p d S t books} (k : Logged a s μ (noted st j p d) L T z) (q : L.proved j g = some (pulled books S, hands a s μ st z j g S, some t))
    (e : T (.inr (.summary ⟨j, g, fun c v => Checks.delta S t c (unfold books v.1, Engine.masks j g S c v.2)⟩)) = some sm) (n : st.known ≠ none) :
    Logged a s μ (noted st j p (update d sm True)) L T z where
  first := k.first
  signed i x c := by
    by_cases b : i = j ∧ x = sm
    · obtain ⟨rfl, rfl⟩ := b
      refine ⟨g, _, _, t, _, q, e, n, fun v l c => ?_⟩
      rw [masked_hands (ω := 0) n, delta_pull]
      exact congrArg (fun h => Checks.delta S t c (h, _)) (unfold_tab _ v 0)
    refine k.signed i x ?_
    by_cases b' : i = j
    · subst b'
      rw [noted_self] at c ⊢
      simpa [show x ≠ sm from fun e => b ⟨rfl, e⟩] using c
    · rwa [noted_ne b'] at c ⊢
  fresh i x c := k.fresh i x (by
    by_cases b : i = j
    · subst b; rwa [noted_self] at c ⊢
    · rwa [noted_ne b] at c ⊢)
  foul := k.foul
theorem Logged.answer (fit : J.Fits a.2) (fits : G.Fits) (k : Logged a s μ st L T w.tables) (kn : st.known ≠ none) (kn' : w.1.1.2.known ≠ none)
    (o : l ∉ G.corrupt) (ad : y.Admitted) (e : T (.inr (.summary y)) = some sm) (sg : y.j ∈ G.corrupt ∨ (st.party y.j).notes.signed sm) (v) :
    Logged a s μ st (noteAnswer L y.j sm l (marks a s μ st w.tables y sm) v) T w.tables where
  first i d Y q := by
    by_cases c : i = y.j ∧ d = sm
    · obtain ⟨rfl, rfl⟩ := c
      exact ⟨y, e, kn, Option.some.inj (q.symm.trans answer_self)⟩
    exact k.first i d Y ((answer_ne c).symm.trans q)
  signed := k.signed
  fresh := k.fresh
  foul f := f.elim k.foul fun f => by_contra fun c => answer_fair fit fits k kn kn' o ad e sg c f

/-! ## The steps -/

theorem mem_oracle {x : J.Hash} {r} (hr : r ∈ (lawWith (simHost J) (inner (.inr (.inr x))) (L, w)).support) :
    r.2.1 = L ∧ r.2.2.1 = w.1 ∧ Grows w.2 r.2.2.2 ∧ r.2.2.2 (.inr x) = some r.1 := by
  rw [sim_inner, low, PMF.map_comp] at hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨rfl, rfl, ro_grows hv⟩
theorem log_account {fits} (h : (st.party j).notes.trail ≠ [] → Ready fits H a s μ st w.tables j) (k : Logged a s μ st L w.2 w.tables) :
    ∀ r ∈ (lawWith (simHost J) (acting H a s μ (.inr (.account j items)) st) (L, w)).support, Logged a s μ r.1.2 r.2.1 r.2.2.2 w.tables := by
  have same {L T} (k : Logged a s μ st L T w.tables) : Logged a s μ (st.put j { st.party j with notes := (st.party j).notes }) L T w.tables := by
    rwa [show st.put j { st.party j with notes := (st.party j).notes } = st by simp only [State.put, update_eq_self]]
  intro r₀ h₀
  obtain ⟨r, hr, e₀⟩ := mem_lawWith_map.1 h₀
  clear h₀
  subst e₀
  unfold account at hr
  dsimp only at hr
  split_ifs at hr with c
  swap
  · cases mem_lawWith_pure.1 hr; exact same k
  obtain ⟨⟨g, L₁, w₁, T₁⟩, hx, h₁⟩ := mem_lawWith_seq.1 hr
  clear hr
  obtain ⟨e₁, e₂, b, -⟩ := mem_oracle hx
  dsimp only at e₁ e₂ b h₁
  subst e₁ e₂
  replace k := k.grow b
  revert h₁
  rcases n : (st.party j).notes.proved g with _ | t <;> intro h₁
  swap
  · cases mem_lawWith_pure.1 h₁; exact same k
  obtain ⟨x, hx', h₂⟩ := mem_lawWith_seq.1 h₁
  clear h₁
  rw [sim_prove] at hx'
  obtain ⟨⟨t, w₂⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx'
  have k' := (k.grow (law_grows _ _ _ hy)).proof (h c.1) c n t
  rcases t with _ | t
  · cases mem_lawWith_pure.1 h₂; exact k'
  obtain ⟨⟨sm, L₃, w₃⟩, hz, h₃⟩ := mem_lawWith_seq.1 h₂
  obtain ⟨e₃, -, b', e⟩ := mem_oracle hz
  dsimp only at e₃
  subst e₃
  cases mem_lawWith_pure.1 h₃
  exact (k'.grow b').sign proof_self e (h c.1).known
theorem log_answer (fit : J.Fits a.2) (fits : G.Fits) (kn : st.known = none ↔ w.1.1.2.known = none) (k : Logged a s μ st L w.2 w.tables) :
    ∀ r ∈ (lawWith (simHost J) (acting H a s μ (.inr (.answer l y)) st) (L, w)).support, Logged a s μ r.1.2 r.2.1 r.2.2.2 w.tables := by
  intro r hr
  rw [acting] at hr
  split_ifs at hr with c
  swap
  · cases mem_lawWith_pure.1 hr; exact k
  obtain ⟨⟨sm, L₁, w₁, T₁⟩, hx, h₁⟩ := mem_lawWith_seq.1 hr
  clear hr
  obtain ⟨e₁, e₂, b, e⟩ := mem_oracle hx
  dsimp only at e₁ e₂ b e h₁
  subst e₁ e₂
  split_ifs at h₁ with q
  swap
  · cases mem_lawWith_pure.1 h₁; exact k.grow b
  rw [lawWith_seq, sim_inner, low, PMF.pure_map, PMF.pure_bind, lawWith_map, sim_answer, PMF.map_comp] at h₁
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
  exact (k.grow b).answer (w := w) fit fits c.1 (mt kn.2 c.1) c.2.1 c.2.2 e q _
/-- The calls of batches. -/
def batch : J.Inner ⊕ J.accounts.Act → Bool | .inl (.inl (.inl _)) => true | _ => false
/-- An account or an answer changes notes on accounts alone, and leaves the batches as they are. -/
theorem special_still {σ : Type} {h : (x : J.Inner ⊕ J.accounts.Act) → σ → PMF (Two J.Told Accounting.Act.Ans x × σ)} {P : σ → Prop}
    (ho : ∀ x u, batch x = false → P u → ∀ r ∈ (h x u).support, P r.2) {x : J.Calls} (q : Special x) {u : σ} (i : P u) :
    ∀ r ∈ (lawWith h (acting H a s μ x st) u).support, P r.2 ∧ ∃ j p d, r.1.2 = noted st j p d := by
  have one {x u r} (c : batch x = false) (i : P u) (hr : r ∈ (lawWith h (call x) u).support) : P r.2 := ho x u c i r (lawWith_call h x u ▸ hr)
  have same (j) : st = noted st j (st.party j).notes.proved (st.party j).notes.signed := by simp only [noted, State.put, update_eq_self]
  intro r hr
  rcases special q with ⟨j, l, rfl⟩ | ⟨l, y, rfl⟩
  · obtain ⟨r', h₁, e₀⟩ := mem_lawWith_map.1 hr
    clear hr
    subst e₀
    obtain ⟨p, d, e⟩ := lawWith_leaves (account_notes _ _) _ r' h₁
    refine ⟨account_inv (P := P) (fun z u i r hr => one rfl i hr) (fun g S u i r hr => ?_) i r' h₁, j, p, d, by simp only [accounted, e, noted]⟩
    obtain ⟨x, hx, h₂⟩ := mem_lawWith_seq.1 hr
    exact one rfl (one rfl i hx) h₂
  · rw [acting] at hr
    split_ifs at hr
    swap
    · cases mem_lawWith_pure.1 hr; exact ⟨i, l, _, _, same l⟩
    obtain ⟨x, hx, h₁⟩ := mem_lawWith_seq.1 hr
    split_ifs at h₁
    swap
    · cases mem_lawWith_pure.1 h₁; exact ⟨one rfl i hx, l, _, _, same l⟩
    obtain ⟨x', hx', h₂⟩ := mem_lawWith_seq.1 h₁
    obtain ⟨r', h₃, e₀⟩ := mem_lawWith_map.1 h₂
    exact e₀ ▸ ⟨one rfl (one rfl (one rfl i hx) hx') h₃, l, _, _, same l⟩
end ExactSeeds.Robust.Join.Proof.Acc
