import Gyre.Party.Proof.SeedRead
/-! # Couple: the left game follows the right one until secrets meet -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Member
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids links : Fin p.N → Seed}
  {a : ℕ} {k : Early p a} {L : Lazy p} {R : Right p}

def moved (x : Move) (u : Right p) : ℕ → ℕ := match x with
  | .deliver n _ => if ∃ y ∈ u.st.procs[n]?, Waits y.member then Function.update u.dealt n u.m else u.dealt | _ => u.dealt
theorem laid_at {q : Slot p.N → Option Pt} (inj : ∀ j j', ∀ y ∈ q j, y ∈ q j' → j = j') {e τ j y} (h : y ∈ q j) : laid q e τ y = some (e j) := by
  unfold laid; rw [dif_pos ⟨j, h⟩]; exact congrArg (fun j => some (e j)) (inj j _ y h (Exists.choose_spec (⟨j, h⟩ : ∃ j, y ∈ q j))).symm
theorem tag_key {l t} (h : tagOf l = some t) (c : t = .key ∨ t = .coin) : l = .dealtKey ∨ l = .spareCoins := by
  rcases c with rfl | rfl <;> cases l <;> simp_all [tagOf]
theorem Link.move (T : Link ids links k L R) (hN : p.N ≤ 128) (ha : a < 2 ^ 64) (hm : L.m < a) (x : Move) :
    let v := k ⟨L.m, hm⟩; let y := apply κ g H E Ends wide ids x L.st v.2; let q := place κ g wide ids links x L.st L.gh v.1 v.2
    let R' : Right p := { R with st := reseed 0 (apply κ g H E Ends wide ids x R.st v.2).2, m := R.m + 1, dealt := moved x R }
    ¬ R'.st.Clash → ¬ Bad ids links k R' → y.1 = (apply κ g H E Ends wide ids x (R.full k) v.2).1 ∧
      Link ids links k ⟨y.2, ghost L.st y.2 L.gh v.2, laid q v.2 L.τ, L.m + 1, L.dead ∨ ¬ Fresh L.τ q⟩ R' := by
  intro v y q R' nc nb
  have es : R'.st = reseed 0 y.2 := by show reseed 0 _ = _; rw [T.st]; exact (apply_reseed x _).1
  rw [es, clash_reseed] at nc
  obtain ⟨inj, A⟩ := apart_of fun h => nb (.inl h)
  have S : Sound k L.st L.gh (⟨L.m, hm⟩ : Fin a) := T.sound
  obtain ⟨-, g1, -, g3⟩ := goes (x := x) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (κ := κ) (g := g) S ha rfl rfl
  have S' := sound_next (x := x) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (κ := κ) (g := g) S A ha rfl rfl
  have pi := place_inj (κ := κ) (g := g) (wide := wide) (ids := ids) (x := x) (v := v.1) (e := v.2) S hN inj
  -- a process that is dealt after the move was dealt before, or deals in this move
  have back (n : ℕ) (z) (hz : y.2.procs[n]? = some z) (w : ¬ Waits z.member) : (∃ u, L.st.procs[n]? = some u ∧ ¬ Waits u.member ∧ Goes u z ∧ moved x R n = R.dealt n) ∨
      ∃ b u B, x = .deliver n b ∧ ¬ 2 ^ 62 ≤ b.length ∧ L.st.procs[n]? = some u ∧ opens (base κ g) u.member b = some B ∧ moved x R n = L.m := by
    rcases g3 n z hz with ⟨u, hu⟩ | h
    swap; exact absurd h.2.2.2.2.1 w
    obtain ⟨z', hz', G, -⟩ := g1 n u hu; cases hz.symm.trans hz'
    have wr (n' : ℕ) : (∃ y ∈ R.st.procs[n']?, Waits y.member) ↔ ∃ y, L.st.procs[n']? = some y ∧ Waits y.member := by
      simp only [T.st, reseed_get, Option.mem_def, Option.map_eq_some_iff]
      exact ⟨fun ⟨_, ⟨x, h, rfl⟩, s⟩ => ⟨x, h, s⟩, fun ⟨x, h, s⟩ => ⟨_, ⟨x, h, rfl⟩, s⟩⟩
    by_cases c : Waits u.member
    · have fit : ∀ y ∈ L.st.procs, Fit y.member := fun y h => let ⟨n, h⟩ := List.getElem?_of_mem h; (S.procs n y h).1
      have other {n' z'} (e : y.2.procs = L.st.procs.set n' z') (c' : n' ≠ n) : False := by
        rw [e, List.getElem?_set_ne c', hu] at hz; cases hz; exact w c
      obtain ⟨-, -, h⟩ := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x v.2 fit
      rcases h with ⟨e, -⟩ | ⟨_, _, _, -, -, -, -, e, -⟩ | ⟨n', _, _, u', z', -, h, e, -, -, ph⟩ | ⟨n', b, u', z', rfl, hb, h, e, -, W, -⟩
      · rw [e, hu] at hz; cases hz; exact absurd c w
      · rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hu).1, hu] at hz; cases hz; exact absurd c w
      · obtain rfl : n' = n := by_contra (other e)
        cases h.symm.trans hu; rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at hz; cases hz
        exact absurd (by unfold Waits; rw [ph]; exact c) w
      · obtain rfl : n' = n := by_contra (other e)
        cases h.symm.trans hu; rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1] at hz; cases hz
        have := W c; revert this
        cases hB : opens (base κ g) u.member b with
        | none => exact fun h => absurd h w
        | some B => exact fun _ => .inr ⟨b, u, B, rfl, hb, h, hB, by simp only [moved, if_pos ((wr _).2 ⟨u, h, c⟩), Function.update_self, T.m]⟩
    · refine .inl ⟨u, hu, c, G, ?_⟩
      unfold moved; split
      · split
        · exact Function.update_of_ne (fun e => by subst e; obtain ⟨u', h, w'⟩ := (wr _).1 ‹_›; cases hu.symm.trans h; exact c w') ..
        · rfl
      · rfl
  have incell {u z : Drawn.Proc p} (G : Goes u z) (w : ¬ Waits u.member) (y) : InCell z y ↔ InCell u y := by
    obtain ⟨-, d2, d3⟩ := G.dealt w; unfold InCell Cell; rw [d2, d3, G.party]
  have seeds (n : ℕ) (z) (hz : y.2.procs[n]? = some z) (w : ¬ Waits z.member) : (timed k (moved x R n) 0).2 .session = z.wallet.seed := by
    rcases back n z hz w with ⟨u, hu, c, G, e⟩ | ⟨b, u, B, hx, hb, hu, hB, e⟩
    · rw [e, (G.dealt c).2.2]; exact T.seeds n u hu c
    · obtain ⟨z', -, hz', -, -, f, -⟩ := delivered (st' := y.2) S ha rfl hx hb hu; cases hz.symm.trans hz'
      rw [e, timed, dif_pos hm, (f B hB).2.2.1]
  have shown : R.shown ⊆ R'.shown := fun n hn => by
    obtain ⟨u, hu, sh⟩ := T.shown.1 hn; obtain ⟨z, hz, G, -⟩ := g1 n u hu
    exact ⟨{ z with wallet.seed := 0 }, by rw [es, Option.mem_def, reseed_get, hz]; rfl, G.shown sh⟩
  have fresh : Fresh L.τ q := ⟨fun j w hw => by
    by_contra c
    have nm := not_marked (st' := y.2) S A ha rfl rfl hN nc hw
    cases e : R.τ w with
    | none => exact nm (T.marks w e c)
    | some v =>
      obtain ⟨l, sh, h1, h2, h3, h4⟩ := T.seen w v e
      rcases mark_hit (mark_new (st' := y.2) S A ha rfl rfl hw) h2 with h | ⟨c1, c2, n, z, hz, wz, c3⟩
      · exact nb (.inr (.inl ⟨_, h1, h⟩))
      have km : ¬ ∃ (n : ℕ) (u : Drawn.Proc p), L.st.procs[n]? = some u ∧ ¬ Waits u.member ∧ InCell u w := fun ⟨n, u, a, b, c⟩ => nm (by
        obtain ⟨t, b', u'⟩ := w; rcases c1 with rfl | rfl <;> exact ⟨c2, n, u, a, b, c.2.2⟩)
      rcases back n z hz wz with ⟨u, hu, c, G, -⟩ | ⟨b, u, B, -, -, hu, hB, -⟩
      · exact km ⟨n, u, hu, c, (incell G c w).1 ⟨c1, c2, c3⟩⟩
      · obtain ⟨j, c3⟩ := c3
        refine nb (.inr (.inr ⟨_, h1, tag_key h2 c1, n, fun hn => ?_,
          { z with wallet.seed := 0 }, by rw [es, Option.mem_def, reseed_get, hz]; rfl, wz, ?_⟩))
        · obtain ⟨u', h', s⟩ := T.shown.1 (h3 hn); cases hu.symm.trans h'; exact shown_dealt s (opens_some (digest_len κ g) hB).1
        · show _ = List.ofFn ((timed k (moved x R n) 0).2 .session) ++ _ ++ _
          rw [seeds n z hz wz]; exact c3 ▸ (cell_take ((S'.procs n z hz).1.dealt (not_waits.1 wz)).2.2 j).1, pi⟩
  have old {w c} (h : L.τ w = some c) : laid q v.2 L.τ w = some c := by
    unfold laid; rw [dif_neg fun ⟨j, hj⟩ => by simp [fresh.1 j w hj] at h, h]
  refine ⟨?_, congrArg (· + 1) T.m, es, fun h => h.elim T.alive (· fresh), S', seeds, fun w h h' => ?_, fun w c h => ?_, fun n z hz w l => ?_⟩
  · rw [Right.full, T.st, reseed_reseed]; exact ((apply_reseed x _).2 T.seeds).symm
  · by_cases c : ∃ j, w ∈ q j
    · exact mark_new (st' := y.2) S A ha rfl rfl c.choose_spec
    · exact mark_keep (st' := y.2) S A ha rfl rfl (T.marks w h (by simpa only [laid, dif_neg c] using h'))
  · obtain ⟨l, sh, h1, h2, h3, h4⟩ := T.seen w c h
    refine ⟨l, sh, h1, h2, h3.trans shown, h4.imp (fun h4 => ?_) fun h4 => ⟨old h4.1, fun n hn z hz i => ?_⟩⟩
    · obtain ⟨n, u, hu, wu, i⟩ := h4; obtain ⟨z, hz, G, -⟩ := g1 n u hu; exact ⟨n, z, hz, (G.dealt wu).1, (incell G wu w).2 i⟩
    · obtain ⟨u, hu, s⟩ := T.shown.1 (h3 hn); obtain ⟨z', hz', G, -⟩ := g1 n u hu; cases hz.symm.trans hz'
      exact h4.2 n hn u hu ((incell G (shown_dealt s) w).1 i)
  · rcases back n z hz w with ⟨u, hu, c, G, -⟩ | ⟨b, u, B, hx, hb, hu, hB, -⟩
    · obtain ⟨-, d2, d3⟩ := G.dealt c; unfold cellOf; rw [d2, d3, G.party]; exact (T.cells n u hu c l).imp old old
    · obtain ⟨z', -, hz', pz, -, f, -⟩ := delivered (st' := y.2) S ha rfl hx hb hu; cases hz.symm.trans hz'
      obtain ⟨-, c2, c3, c4⟩ := f B hB
      unfold cellOf; rw [c2, c3, pz, (c4 l).1, (c4 l).2]; subst hx
      exact ⟨laid_at pi (by simp only [place, if_neg hb, hu, Option.bind_some, hB, Option.map_some, Option.mem_def]; rfl),
        laid_at pi (by simp only [place, if_neg hb, hu, Option.bind_some, hB, Option.map_some, Option.mem_def]; rfl)⟩
theorem until_lost {Q α σ τ : Type} {Rp : Q → Type} {h : (x : Q) → σ → PMF (Rp x × σ)} {h' : (x : Q) → τ → PMF (Rp x × τ)} {c : Q → ℕ}
    {J : ℕ → τ → Prop} {Lost : τ → Prop} {Rel : σ → τ → Prop}
    (keep : ∀ x n t, c x ≤ n → J n t → ∀ r ∈ (h' x t).support, J (n - c x) r.2 ∧ (Lost t → Lost r.2))
    (step : ∀ x n s t, c x ≤ n → J n t → Rel s t → Coupled (fun r r' => Lost r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (h2 : ∀ r, Lost r.2 → F' r = 1) (h3 : ∀ a s t, Rel s t → F (a, s) ≤ F' (a, t))
    {P : Prog Q Rp α} {n s t} (hP : P.Spent c n) (j : J n t) (r : Lost t ∨ Rel s t) : mean (lawWith h P s) F ≤ mean (lawWith h' P t) F' := by
  have lost (P : Prog Q Rp α) : ∀ n t, P.Spent c n → J n t → Lost t → 1 ≤ mean (lawWith h' P t) F' := by
    induction P with
    | ret a => intro n t _ _ l; simp [lawWith, h2 (a, t) l]
    | draw l f ih => intro n t s j b; rw [lawWith, mean_bind]; exact le_mean _ fun u _ => ih u n t (s u) j b
    | ask x f ih =>
      intro n t s j b; rw [lawWith, mean_bind]
      exact le_mean _ fun u hu => ih u.1 _ u.2 (s.2 _) (keep x n t s.1 j u hu).1 ((keep x n t s.1 j u hu).2 b)
  rcases r with r | r
  · exact (mean_le _ fun a _ => h1 a).trans (lost P n t hP j r)
  induction P generalizing n s t with
  | ret a => simpa [lawWith] using h3 a s t r
  | draw l f ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b (hP b) j r
  | ask x f ih =>
    simp only [lawWith, mean_bind]
    have := step x n s t hP.1 j r (fun u => mean (lawWith h (f u.1) u.2) F)
      (fun u => if u ∈ (h' x t).support then mean (lawWith h' (f u.1) u.2) F' else ⊤) (fun u => mean_le _ fun a _ => h1 a) fun u u' e => by
        split
        · have k := (keep x n t hP.1 j u' ‹_›).1
          rcases e with e | ⟨e, e'⟩
          · exact (mean_le _ fun a _ => h1 a).trans (lost _ _ _ (hP.2 _) k e)
          · rw [e]; exact ih _ (hP.2 _) k e'
        · exact le_top
    rw [one_mul, add_zero] at this
    exact this.trans (mean_mono _ fun u hu => by rw [if_pos hu])
def Held (a n : ℕ) (R : Right p) : Prop := R.m + n ≤ a ∧ ∀ y ∈ R.st.procs, Fit y.member ∧ y.member.calls ≤ R.m
theorem right_keeps (ha : a < 2 ^ 64) {n} (hn : 1 ≤ n) (J : Held a n R) (x : Move) (d : Draw p) :
    let R' : Right p := { R with st := reseed 0 (apply κ g H E Ends wide ids x R.st d).2, m := R.m + 1, dealt := moved x R }
    Held a (n - 1) R' ∧ (R.st.Clash ∨ Bad ids links k R → R'.st.Clash ∨ Bad ids links k R') := by
  intro R'
  obtain ⟨-, -, h⟩ := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x d fun y h => (J.2 y h).1
  generalize hs : (apply κ g H E Ends wide ids x R.st d).2 = s' at h
  have es : R'.st = reseed 0 s' := hs ▸ rfl
  have refl {y} (h : y ∈ R.st.procs) : Goes y y := ⟨rfl, (J.2 y h).1, le_rfl, id, fun h => ⟨h, rfl, rfl⟩⟩
  have key : (∀ z ∈ s'.procs, Fit z.member ∧ z.member.calls ≤ R.m + 1) ∧ ∀ (n : ℕ) y, R.st.procs[n]? = some y → ∃ z, s'.procs[n]? = some z ∧ Goes y z := by
    have old {z} (h : z ∈ R.st.procs) : Fit z.member ∧ z.member.calls ≤ R.m + 1 := ⟨(J.2 z h).1, (J.2 z h).2.trans (Nat.le_succ _)⟩
    have set {n y z} (h : R.st.procs[n]? = some y) (e : s'.procs = R.st.procs.set n z) (G : Goes y z) (c : z.member.calls ≤ y.member.calls + 1) :
        (∀ z ∈ s'.procs, Fit z.member ∧ z.member.calls ≤ R.m + 1) ∧ ∀ (n : ℕ) y, R.st.procs[n]? = some y → ∃ z, s'.procs[n]? = some z ∧ Goes y z := by
      refine ⟨fun w hw => (List.mem_or_eq_of_mem_set (e ▸ hw)).elim old fun e => e ▸ ⟨G.fit, by have := (J.2 y (List.mem_of_getElem? h)).2; omega⟩, fun n' y' h' => ?_⟩
      by_cases c' : n = n'
      · subst c'; cases h.symm.trans h'; exact ⟨z, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], G⟩
      · exact ⟨y', by rw [e, List.getElem?_set_ne c', h'], refl (List.mem_of_getElem? h')⟩
    rcases h with ⟨e, -⟩ | ⟨_, _, y, -, -, -, -, e, -, h2, -, h4⟩ | ⟨n, _, _, y, z, -, h, e, G, c, -⟩ | ⟨n, b, y, z, -, -, h, e, G, -⟩
    · exact ⟨fun z h => old (e ▸ h), fun n y h => ⟨y, e ▸ h, refl (List.mem_of_getElem? h)⟩⟩
    · exact ⟨fun z h => (List.mem_append.1 (e ▸ h)).elim old fun h => List.mem_singleton.1 h ▸ ⟨h2, by omega⟩,
        fun n y h => ⟨y, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], refl (List.mem_of_getElem? h)⟩⟩
    · exact set h e G (c ▸ Nat.le_succ _)
    · have := G (by have := (J.2 y (List.mem_of_getElem? h)).2; have := J.1; omega); exact set h e this.1 this.2.le
  refine ⟨⟨by have := J.1; show R.m + 1 + _ ≤ a; omega, fun z hz => ?_⟩, fun h => h.imp (fun ⟨n, m, c, y, hy, y', hy', r⟩ => ?_)
    (·.imp id (·.imp id fun ⟨l, h1, h2, n, h3, y, hy, w, e⟩ => ?_))⟩
  · obtain ⟨n, hz⟩ := List.getElem?_of_mem hz; rw [es, reseed_get] at hz
    obtain ⟨z, h, rfl⟩ := Option.map_eq_some_iff.1 hz; exact key.1 z (List.mem_of_getElem? h)
  · obtain ⟨z, hz, G⟩ := key.2 n y hy; obtain ⟨z', hz', G'⟩ := key.2 m y' hy'
    have a := G.dealt (not_waits.2 r.2.1); have b := G'.dealt (not_waits.2 r.2.2.1)
    exact es ▸ clash_reseed.2 ⟨n, m, c, z, hz, z', hz', by rw [G.party, G'.party, r.1], not_waits.1 a.1, not_waits.1 b.1, by rw [a.2.1, b.2.1, r.2.2.2]⟩
  · obtain ⟨z, hz, G⟩ := key.2 n y hy; have a := G.dealt w
    refine ⟨l, h1, h2, n, h3, { z with wallet.seed := 0 }, by rw [es, Option.mem_def, reseed_get, hz]; rfl, a.1, ?_⟩
    have : moved x R n = R.dealt n := by
      unfold moved; split
      · split
        · exact Function.update_of_ne (fun e => by subst e; obtain ⟨u', h, w'⟩ := ‹∃ _, _›; cases hy.symm.trans h; exact w w') ..
        · rfl
      · rfl
    show _ = List.ofFn ((timed k (moved x R n) 0).2 .session) ++ z.member.batch.sid ++ word z.party
    rw [this, a.2.1, G.party]; exact e
theorem coupled_maps {α β γ : Type} {l : PMF α} {f : α → β} {f' : α → γ} {Rel : β → γ → Prop} (h : ∀ a, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (l.map f) (l.map f') := Coupled.map ((Coupled.refl l).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)
theorem won_on_reseed {NG N y f} {s : Drawn.State p} (h : Won H E NG N y s) : Won H E NG N y (reseed f s) := by
  have o : (reseed f s).opens = s.opens := by
    unfold Drawn.State.opens; congr 1; rw [List.flatMap_def, List.flatMap_def]; congr 1
    exact List.ext_getElem? fun n => by simp only [List.getElem?_map, reseed_get]; cases s.procs[n]? <;> rfl
  unfold Won Drawn.State.born at *; rw [o]; exact h
theorem couple : Couple := fun p κ H E Ends wide NG N 𝒜 _ a g hN ha hc ids links kem k => by
  have one {x : Move} {n} (L : Lazy p) (R : Right p) (hn : 1 ≤ n) (J : Held a n R) (T : Link ids links k L R) (w : Seed × Draw p) :=
    show _ ∨ _ from by
      have hm : L.m < a := by have := J.1; have := T.m; omega
      have := T.move (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) hN ha hm x
      dsimp only at this
      rw [show k ⟨L.m, hm⟩ = timed k L.m w by rw [timed, dif_pos hm]] at this
      exact (imp_iff_not_or.1 fun h => this (not_or.1 h).1 (not_or.1 h).2).imp_left not_not.1
  refine until_lost (c := fun x => (!(x matches .hash _)).toNat) (J := Held a) (Lost := fun R => R.st.Clash ∨ Bad ids links k R)
    (Rel := Link ids links k) (fun x n R hn J r hr => ?_) (fun x n L R hn J T => ?_) (fun _ => ind_le_one _) (fun r h => ind_pos (.inr h))
    (fun y L R T => ind_mono fun h => .inl (T.st ▸ won_on_reseed (h.resolve_right T.alive))) (.of_calls (hc _).2) ⟨by simp [Right.start], by simp [Right.start, blank]⟩ (.inr ?_)
  · cases x
    case hash =>
      obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨J, fun h => h.imp id (·.imp id (·.imp (fun ⟨y, a, b⟩ => ⟨y, .tail _ a, b⟩) fun ⟨y, a, b⟩ => ⟨y, .tail _ a, b⟩))⟩
    all_goals obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact right_keeps ha hn J _ _
  · obtain ⟨st, τ, m, dealt, log⟩ := R; obtain rfl : m = L.m := T.m
    cases x
    case hash x => exact coupled_maps fun s => (imp_iff_not_or.1 fun h => T.read hN x s (not_or.1 h).2).imp_left not_not.1
    case link => exact coupled_maps (one (x := .link _ _) L _ hn J T)
    case record => exact coupled_maps (one (x := .record _) L _ hn J T)
    case join => exact coupled_maps (one (x := .join _ _) L _ hn J T)
    case deliver => exact coupled_maps (one (x := .deliver _ _) L _ hn J T)
    case approve => exact coupled_maps (one (x := .approve _ _ _) L _ hn J T)
    case endorse => exact coupled_maps (one (x := .endorse _ _ _) L _ hn J T)
  · refine ⟨rfl, rfl, id, ⟨rfl, by simp [blank], by simp, by simp [blank]⟩, by simp [blank], fun y _ h => ?_, by simp [Right.start], by simp [blank]⟩
    obtain ⟨t, b, u⟩ := y
    obtain ⟨i, rfl, rfl⟩ : ∃ i, t = .kem ∧ b = inp (List.ofFn (links i)) := by by_contra c; exact h (dif_neg c)
    exact ⟨i, by rw [inp_val (by simp)]; exact List.take_of_length_le (by simp)⟩
end Gyre.Party.Seeds
