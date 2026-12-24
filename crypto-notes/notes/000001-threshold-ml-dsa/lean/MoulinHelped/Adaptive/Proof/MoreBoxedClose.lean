import MoulinHelped.Adaptive.Proof.MoreBoxedSum
import MoulinHelped.Adaptive.Proof.MoreBoxedBefore
/-! # A round closes -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

/-- The matrix, which the move for z reads. -/
def matFor (key : KeyInfo) : Step → OverIdeal Mat | .accept _ => viaIdeal (call (Ora.a key.rho)) | _ => pure 0
/-- The calls as the round d closes. -/
theorem close_calls {a : OnlineRun G} {key : KeyInfo} {Sq : ℕ → Fin 4 → Prop} (tame : Tame Sq l) (few : Few G Sq) (r : Round C d)
    (sp : ∀ k ∈ C.ts d, k < 32 → Sq (8 * a.own.1 + k / 4) (.ofNat 4 k)) {β : Type} (F : OutputShares → β) :
    let f (k : ℕ) := (tryAt l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k)).map
      (one g a.transcript.task.row (g (.a key.rho)) (C.rep d 3).request σ k (stepOf g C d))
    ∃ τ l₁, Goes (box G g) ((matFor key (stepOf g C d)) >>= fun M =>
        Sim.step key a (d.past.headD {}).request σ (stepOf g C d) M >>= fun v => pure (F v)) l τ (F (∑ k : Fin 32, (f k).elim 0 (·.1))) l₁ ∧
      seen τ = [] ∧ Tame Sq l₁ ∧ bare l₁ = bare l ∧
      (∀ k < 32, tryAt l₁ key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k) = (f k).map (·.2)) ∧
      (∀ key' b i, key' ≠ key.keyNo ∨ b / 8 ≠ a.own.1 → tryAt l₁ key' b i = tryAt l key' b i) ∧
      ∀ key' mu, mu ∈ musAt l₁ key' ↔ mu ∈ musAt l key' ∨ key' = key.keyNo ∧ (∃ A img, stepOf g C d = .w A img) ∧ ∃ k ∈ C.ts d, k < 32 ∧
        ∃ y ∈ tryAt l key.keyNo (8 * a.own.1 + k / 4) (.ofNat 4 k), y.2.2.2.stage = .made ∧ mu = Up.Table.mu g y.2.2.1 (C.msg d) := by
  intro f
  have req (M) : Sim.step key a (d.past.headD {}).request σ (stepOf g C d) M = Sim.step key a (C.rep d 3).request σ (stepOf g C d) M := by
    rcases r.three.eq_or_lt with h3 | h3
    · rw [head_root r.under h3.symm]
    · have := height_step (g := g) (show C.at d = 3 + (C.at d - 3) by omega) (by have := r.most; omega)
      generalize stepOf g C d = x at this
      cases x <;> first | rfl | (simp only [height] at this; omega)
  obtain ⟨M, τ₁, go₁, s₁, hM⟩ : ∃ M τ₁, Goes (box G g) (matFor key (stepOf g C d)) l τ₁ M l ∧
      seen τ₁ = [] ∧ (height (stepOf g C d) = 2 → M = g (.a key.rho)) := by
    generalize stepOf g C d = x
    cases x
    case accept =>
      obtain ⟨τ₁, go, s⟩ := goes_via (G := G) (g := g) (call (Ora.a key.rho)) (Up.fixed_call ..) (Hop.noDraw_call _) l
      exact ⟨_, τ₁, go, s, fun _ => rfl⟩
    all_goals exact ⟨0, [], goes_pure.2 ⟨rfl, rfl, rfl⟩, rfl, nofun⟩
  obtain ⟨τ₂, l₁, go₂, s₂, rest⟩ := step_eval (g := g) key a (C.rep d 3).request σ (stepOf g C d) M tame few sp
  have e (k b) : one g a.transcript.task.row M (C.rep d 3).request σ k (stepOf g C d) b =
      one g a.transcript.task.row (g (.a key.rho)) (C.rep d 3).request σ k (stepOf g C d) b := one_congr (fun _ => ⟨rfl, rfl⟩) hM
  simp only [show ∀ k, one g a.transcript.task.row M (C.rep d 3).request σ k (stepOf g C d) = _ from fun k => funext (e k)] at go₂ rest
  refine ⟨τ₁ ++ (τ₂ ++ []), l₁, go₁.bind (by rw [req]; exact go₂.bind (goes_pure.2 ⟨rfl, rfl, rfl⟩)), ?_, rest⟩
  rw [List.append_nil, seen, Talk.seen_append]
  exact List.append_eq_nil_iff.2 ⟨s₁, s₂⟩
theorem close_form {a : OnlineRun G} {f : Outgoing G OutputShares} {S key K} (e : a.transcript.task = .batch S key K) (hy : n.moved[a.own.1]? = some y) :
    @Sim.close G (Bad.of D) a f s n = matFor key f.step >>= fun M =>
      Sim.step key a (a.transcript.past.headD {}).request (y.secret + n.extra a.own.1) f.step M >>= fun v =>
        let x := n.extra a.own.1 + v; let m := n.mask a.transcript (y.secret + x) f.step
        pure (∑ i ∈ a.transcript.task.signers \ D, (f.body (additiveShares a.transcript.task i
            (s.sharesOf a.own.1 i + zeroOn D a.transcript.task.committee i • x))).sum + m,
          { n with
            extra := update n.extra a.own.1 x
            sums := update n.sums a.transcript ((f.body (update (y.secret + x) .part 0)).sum + m) }) := by
  simp only [Sim.close, e, hy, corrupt_of]
  generalize f.step = x
  cases x <;> rfl
/-- The round d closes. -/
theorem Boxed.close {a : OnlineRun G} {f : Outgoing G OutputShares} (h : Boxed g Sx Sp Cl w n l) (ro : Roster w) (ch : Chain Sx Sp w Cl)
    (ch' : Chain Sx Sp w fun e => Cl e ∨ e = d) (few : Few G (onBlocks Sp)) (new : ¬ Cl d) (hC : C ∈ crowds w) (r : Round C d)
    (hy : n.moved[C.no]? = some y) (ha : a.transcript = d ∧ a.own.1 = C.no) (hf : f.step = stepOf g C d ∧ ∀ o, (f.body o).sum = sumOf g C d o)
    (D : Finset (Party G)) (s : State G) :
    ∃ τ x v l₁, Goes (box G g) (@Sim.close G (Bad.of D) a f s n) l τ (whole g D s n l C y d, { n with extra := x, sums := v }) l₁ ∧ seen τ = [] ∧
      Boxed g Sx Sp (fun e => Cl e ∨ e = d) w { n with extra := x, sums := v } l₁ ∧ bare l₁ = bare l ∧
      (∀ key b i, onBlocks Sx b i → tryAt l₁ key b i = tryAt l key b i) ∧ (∀ key, musAt l key ⊆ musAt l₁ key) ∧
      (∀ e, e ≠ d → v e = n.sums e) ∧ ∀ key, ∀ mu ∈ musAt l₁ key, mu ∈ musAt l key ∨ key = (keyOf C.t).keyNo ∧ ∃ k ∈ C.ts d,
        ∃ b ∈ base C l k, mu = Up.Table.mu g b.2.2.1 (C.msg d) := by
  have : Bad := ⟨fun _ => False⟩
  obtain ⟨rfl, no⟩ := ha
  have task := r.under.t
  obtain ⟨S, key, K, e⟩ : ∃ S key K, C.t = .batch S key K := by
    have b := r.short.1.1
    generalize C.t = ta at b
    cases ta <;> first | exact ⟨_, _, _, rfl⟩ | cases b
  have ek : keyOf C.t = key := by rw [e]; rfl
  have em : mat g C.t = g (.a key.rho) := by rw [e]; rfl
  subst ek
  have X : n.extra C.no = owed g Cl C l y.secret := by rw [h.extra, ro.mem hC, Option.bind_some, hy]; rfl
  have off := ch'.off _ (.inr rfl) C hC r.under
  have low {k} := r.low (k := k) ro hC
  have h3 := r.three
  rw [close_form (task.trans e) (no ▸ hy), hf.1, no]
  simp only [hf.2]
  obtain ⟨τ, l₁, go, sn, tame, br, at', far, mus⟩ := close_calls (g := g) (σ := y.secret + n.extra C.no) (a := a) (key := keyOf C.t) h.tame few r
    (fun k m lt => by rw [onBlocks, no, (block_div _ lt).1, (block_div _ lt).2]; exact (off k m).2) (fun v =>
      let x := n.extra C.no + v; let m := n.mask a.transcript (y.secret + x) (stepOf g C a.transcript)
      ((∑ i ∈ a.transcript.task.signers \ D, sumOf g C a.transcript (additiveShares a.transcript.task i
            (s.sharesOf C.no i + zeroOn D a.transcript.task.committee i • x)) + m,
          { n with
            extra := update n.extra C.no x
            sums := update n.sums a.transcript (sumOf g C a.transcript (update (y.secret + x) .part 0) + m) }) : Vals × Notes G))
  rw [no] at go at' far mus
  generalize hF : (fun k : ℕ => (tryAt l (keyOf C.t).keyNo (8 * C.no + k / 4) (.ofNat 4 k)).map
    (one g a.transcript.task.row (g (.a (keyOf C.t).rho)) (C.rep a.transcript 3).request (y.secret + n.extra C.no) k (stepOf g C a.transcript))) = F at go at'
  have inn (k) (m : k ∈ C.ts a.transcript) : F k = (base C l k).map fun b =>
      one g C.t.row (mat g C.t) (C.rep a.transcript 3).request y.secret k (stepOf g C a.transcript) (after g C a.transcript y.secret k b (C.at a.transcript - 3)).2 := by
    rw [← hF]
    simp only [(h.before ro ch ch' new hC r hy m).1, Option.map_map, task, em]
    refine congrArg (Option.map · _) (funext fun b => one_congr (fun h0 => ⟨rfl, ?_⟩) fun _ => rfl)
    rw [height_step (show C.at a.transcript = 3 + (C.at a.transcript - 3) by omega) (by have := r.most; omega)] at h0
    have : Hidden (mat g C.t) (fun τ => if τ = k then 3 else 0) (n.extra C.no) := by
      rw [X, owed_eq]
      refine Hidden.sum _ fun k' _ => ?_
      by_cases q : k'.val = k
      · rw [q, (h.before ro ch ch' new hC r hy m).2, h0]
        cases base C l k <;> exact .zero
      · exact owedAt_cases _ .zero fun d' top u' _ => gain_hidden (ch.round' ro hC top.1 u').most (if_neg q)
    rw [Pi.add_apply, (this.nonce k).2.2 (by simp), add_zero]
  have step (k b) : after g C a.transcript y.secret k b (C.at a.transcript - 2) =
      let p := after g C a.transcript y.secret k b (C.at a.transcript - 3)
      let q := one g C.t.row (mat g C.t) (C.rep a.transcript 3).request y.secret k (stepOf g C a.transcript) p.2
      (p.1 + q.1, q.2) := by
    rw [show C.at a.transcript - 2 = C.at a.transcript - 3 + 1 by omega, after,
      show C.len + 3 + (C.at a.transcript - 3) = C.len + C.at a.transcript by omega, Crowd.upto_at r.under]
  have out (k) (m : k ∉ C.ts a.transcript) : F k = (tryAt l (keyOf C.t).keyNo (8 * C.no + k / 4) (.ofNat 4 k)).map (0, ·) := by
    rw [← hF]
    exact congrArg (Option.map · _) (funext fun b => one_idle fun q => m (names_mem q))
  have top := top_new ch new hC r
  have X' : n.extra C.no + ∑ k : Fin 32, (F k).elim 0 (·.1) = owed g (fun e => Cl e ∨ e = a.transcript) C l y.secret := by
    rw [X, owed_eq, owed_eq, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases m : k.val ∈ C.ts a.transcript
    · rw [owedAt_top ro ch' hC top r.under m, (h.before ro ch ch' new hC r hy m).2, inn k m, gain]
      cases base C l k with
      | none => exact add_zero _
      | some b => simp only [Option.elim_some, Option.map_some, step]
    · rw [owedAt_other ro ch ch' hC r hC fun q => m q.2, out k m]
      cases tryAt l (keyOf C.t).keyNo (8 * C.no + k / 4) (.ofNat 4 k) <;> exact add_zero _
  have same (key' b i) (q : ¬ (key' = (keyOf C.t).keyNo ∧ b / 8 = C.no ∧ 4 * (b % 8) + i.val ∈ C.ts a.transcript)) : tryAt l₁ key' b i = tryAt l key' b i := by
    by_cases q' : key' = (keyOf C.t).keyNo ∧ b / 8 = C.no
    swap
    · exact far _ _ _ (not_and_or.1 q')
    obtain ⟨rfl, eb⟩ := q'
    obtain ⟨lt, e₁, e₂⟩ := block_mod b i
    have := at' _ lt
    rw [show F _ = _ from out _ fun m => q ⟨rfl, eb, m⟩, ← eb, e₁, e₂, Option.map_map] at this
    exact this.trans (Option.map_id' ..)
  have hid := owed_hidden (g := g) (l := l) (σ := y.secret) ro ch' hC (.inr rfl) r.under
  simp only [X'] at go
  generalize hx : owed g (fun e => Cl e ∨ e = a.transcript) C l y.secret = x at go hid
  have blind (c : Twin) (i o) := sum_blind (g := g) r (hid.smul c) i o n
  have bl := blind 1 a.party (y.secret + gains g C a.transcript l y.secret)
  rw [one_smul, add_assoc, add_sub_cancel] at bl
  have wh : whole g D s n l C y a.transcript = ∑ i ∈ a.transcript.task.signers \ D, sumOf g C a.transcript (additiveShares a.transcript.task i
      (s.sharesOf C.no i + zeroOn D a.transcript.task.committee i • x)) + n.mask a.transcript (y.secret + x) (stepOf g C a.transcript) := by
    rw [whole, bl.2.2]
    refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
    have := (blind (zeroOn D a.transcript.task.committee i) i (s.sharesOf C.no i + zeroOn D a.transcript.task.committee i • gains g C a.transcript l y.secret)).1
    rw [add_assoc, ← smul_add, add_sub_cancel, ← task] at this
    exact this.symm
  rw [← wh] at go
  refine ⟨τ, _, _, l₁, go, sn, ⟨tame, fun no' => ?_, fun C' hC' y' hy' d' top' u' k m => ?_, fun key' b i b₁ hb₁ => ?_, ⟨fun d' nd => ?_, fun C' hC' y' hy' d' cl u' => ?_⟩,
    fun C' hC' d' cl u' k m b hb => ?_⟩, br, fun key' b i six => same _ _ _ fun q => (off _ q.2.2).1 (q.2.1 ▸ six), fun key' mu m => (mus _ _).2 (.inl m),
    fun d' ne => update_of_ne ne .., fun key' mu m => ((mus _ _).1 m).imp_right ?_⟩
  · by_cases q : no' = C.no
    · subst q
      simp only [update_self, ro.mem hC, hy, Option.bind_some, Option.map_some, Option.getD_some, owed_eq' br, hx]
    · simp only [update_of_ne q, h.extra no', owed_eq' br]
      rcases q' : (crowds w)[no']? with _ | C'
      · simp only [Option.bind_none]
      have hC' := List.mem_of_getElem? q'
      have ne : C' ≠ C := fun eq => q (eq ▸ (ro.one _ _ q').1).symm
      have oth (σ' : OutputShares) : owed g (fun e => Cl e ∨ e = a.transcript) C' l σ' = owed g Cl C' l σ' :=
        sum_congr rfl fun k _ => owedAt_other ro ch ch' hC r hC' fun t => ne t.1
      simp only [Option.bind_some, oth]
  · have lt := (ch'.round' ro hC' top'.1 u').low ro hC' m
    rw [base_eq br]
    by_cases q : C' = C ∧ k ∈ C.ts a.transcript
    · obtain ⟨rfl, m'⟩ := q
      obtain rfl := top.unique ro ch' hC' top' r.under u' m' m
      cases hy.symm.trans hy'
      rw [at' k lt, show F k = _ from inn k m', Option.map_map]
      simp only [step]; rfl
    · rw [same _ _ _ fun t => q ?_, h.stage C' hC' y' hy' d' ((top_other ro ch hC r hC' u' m q).1 top') u' k m]
      rw [(block_div _ lt).1, (block_div _ lt).2] at t
      exact ⟨ro.no_inj hC hC' t.2.1, t.2.2⟩
  · by_cases q : key' = (keyOf C.t).keyNo ∧ b / 8 = C.no ∧ 4 * (b % 8) + i.val ∈ C.ts a.transcript
    · exact .inr (.inr ⟨C, hC, q.2.1.symm, q.1, _, .inr rfl, r.under, q.2.2⟩)
    · rw [same _ _ _ q] at hb₁
      exact (h.fresh _ _ _ _ hb₁).imp_right (Or.imp_right fun ⟨C', hC', e₁, e₂, d', cl, rest⟩ => ⟨C', hC', e₁, e₂, d', .inl cl, rest⟩)
  · exact (update_of_ne (fun q => nd (.inr q)) ..).trans (h.sums.1 d' fun q => nd (.inl q))
  · rw [gains_eq br]
    intro σ₁
    have mk : ¬ a.transcript.past.length < d'.past.length ∨ ¬ a.transcript.Pre d' :=
      cl.elim (fun c => .inr (not_pre ch new hC r.under h3 c)) fun q => .inl (by rw [q]; exact lt_irrefl _)
    have mc (x' v) : Notes.mask { n with extra := x', sums := update n.sums a.transcript v } d' σ₁ (stepOf g C' d') = n.mask d' σ₁ (stepOf g C' d') :=
      mask_congr (ch'.round' ro hC' cl u') rfl fun e' lt p => update_of_ne (fun q : e' = a.transcript => by subst q; exact mk.elim (· lt) (· p)) ..
    rw [mc]
    by_cases q : d' = a.transcript
    · subst q
      obtain rfl := ro.apart C hC C' hC' _ r.under u'
      cases hy.symm.trans hy'
      dsimp only
      rw [update_self, bl.2.1, bl.2.2]
    · exact (update_of_ne q ..).trans (h.sums.2 C' hC' y' hy' d' (cl.resolve_right q) u')
  · rw [base_eq br] at hb
    rcases cl with cl | rfl
    · exact (mus _ _).2 (.inl (h.mus C' hC' d' cl u' k m b hb))
    obtain rfl := ro.apart C hC C' hC' _ r.under u'
    rcases h3.eq_or_lt with h3 | h3
    · refine (mus _ _).2 (.inr ⟨rfl, ?_, k, m, low m, b, ?_, base_made hb, rfl⟩)
      · unfold stepOf; rw [← h3]; exact ⟨_, _, rfl⟩
      · rw [Option.mem_def, (h.before ro ch ch' new hC r hy m).1, ← h3, Option.mem_def.1 hb]; rfl
    · obtain ⟨tp, u, at', ts⟩ := top_pred ch' new hC r h3
      have := h.mus C' hC' _ tp.1 u k (ts ▸ m) b hb
      rw [Crowd.msg_congr (Crowd.rep_pre (pred_before _) (by omega) (by omega))] at this
      exact (mus _ _).2 (.inl this)
  · rintro ⟨rfl, -, k, m', -, b, hb, -, rfl⟩
    exact ⟨rfl, k, m', (b.1, b.2.1, b.2.2.1, { b.2.2.2 with stage := .made }), by rw [Option.mem_def, base, tryAt_bare, Option.mem_def.1 hb]; rfl, rfl⟩
end MoulinHelped.Adaptive.More
