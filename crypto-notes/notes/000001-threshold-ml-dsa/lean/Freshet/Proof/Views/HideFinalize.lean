import Freshet.Proof.Views.HidePlain
import Freshet.Proof.Views.HideKeyPoly
import Freshet.Proof.Decode
/-! # Two locks: the coupling of a finalize vote

The step of a finalize vote reads the digest, runs the adversary's checks of the notarization, and, if they pass, reads
the salt and `H` and makes the vote's names. Its calls are well formed (`hf_allWF`). On related outcomes that are not
bad, the game's flag stays down and the facts are kept (`moveC_finalize`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

section
variable {Q σ α β : Type} {R : Q → Type}
theorem hf_allWF_bind {h : (x : Q) → σ → PMF (R x × σ)} {WF : (x : Q) → σ → Prop} {p : Prog Q R α}
    {f : α → Prog Q R β} {s : σ} (hp : AllWF h WF p s)
    (hf : ∀ r ∈ (lawWith h p s).support, AllWF h WF (f r.1) r.2) : AllWF h WF (p >>= f) s := by
  induction p generalizing s with
  | ret a => exact hf (a, s) (by show (a, s) ∈ (PMF.pure (a, s)).support; simp)
  | draw l k ih =>
    intro b hb
    exact ih b (hp b hb) fun r hr => hf r (by
      simp only [lawWith, PMF.mem_support_bind_iff]; exact ⟨b, hb, hr⟩)
  | ask x k ih =>
    refine ⟨hp.1, fun r hr => ih r.1 (hp.2 r hr) fun r' hr' => hf r' ?_⟩
    simp only [lawWith, PMF.mem_support_bind_iff]; exact ⟨r, hr, hr'⟩

/-- Calls that keep an invariant and are well formed under it make a well-formed run. -/
theorem hf_allWF_of_inv {h : (x : Q) → σ → PMF (R x × σ)} {WF : (x : Q) → σ → Prop} (Ok : Q → Bool) (Inv : σ → Prop)
    (hinv : ∀ x s, Ok x = true → Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hwf : ∀ x s, Ok x = true → Inv s → WF x s) (p : Prog Q R α) (hp : p.Calls (fun x => !Ok x) 0) {s : σ}
    (hs : Inv s) : AllWF h WF p s := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (hp b) hs
  | ask x k ih =>
    have hx : Ok x = true := by simpa using hp.1
    refine ⟨hwf x s hx hs, fun r hr => ih r.1 ?_ (hinv x s hx hs r hr)⟩
    have := hp.2 r.1; simpa [hx] using this
end

/-- The lock points, as a test. -/
def hf_lockB : GIn St → Bool | .tag .. => true | .check .. => true | .key .. => true | .pad .. => true | _ => false
theorem hf_lockB_false {w : GIn St} (h : hf_lockB w = false) : ¬ LockPt w := by cases w <;> simp_all [hf_lockB, LockPt]

/-- A call of `hostA` other than a deal keeps the parts and only adds to the table. -/
theorem hf_hostA_keeps (c : LC St) (hc : c.isDeal = false) (σA : SA St) :
    ∀ r ∈ (hostA St c σA).support, r.2.2 = σA.2 ∧ ExtT σA.1 r.2.1 := by
  obtain ⟨T, ψs, φs⟩ := σA
  intro r hr
  rw [hostA_eq c hc, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  refine ⟨rfl, ?_⟩
  exact lawWith_inv (Inv := fun T' => ExtT T T') (fun z t ht r hr x b hb => by
    obtain ⟨e, hv⟩ := mem_ro Point.law hr
    have := ht x b hb
    rw [e]
    by_cases hx : x = z
    · subst hx; rw [hv b this]; simp
    · rw [update_of_ne hx]; exact this) _ (fun _ _ h => h) y hy

/-- The calls of a finalize vote after its digest: plain and adversary calls, its named calls on that digest in its view
with no multipliers, and its row. -/
def hf_ok (v : ℕ) (dig : Dig) : LC St → Bool
  | .pt (.g w) => !hf_lockB w | .pt (.h _) => true | .adv _ => true
  | .named v' α' lab dig' _ => decide (v' = v ∧ α' = 0 ∧ dig' = dig ∧ lab.second = true)
  | .rowVal .. => true | _ => false

/-- **The calls of a finalize vote are well formed.** -/
theorem hf_allWF (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (sL : State St) (σA : SA St)
    (hL : LocksInv σA.2.1 σA.2.2 sL) :
    AllWF (hostA St) WFC (stepL St a (.finalize i v M φ listed chks) sL) σA := by
  obtain ⟨T, ψs, φs⟩ := σA
  simp only at hL
  simp only [stepL]
  split
  · rename_i P k tab ent hP hk ht
    have hψ : ψs v ≠ none := by
      rcases hL v with ⟨h1, -, -⟩ | ⟨ψ, φ', h1, h2, -⟩
      · rw [hP] at h1; cases h1
      · rw [h2]; simp
    split
    · split
      · split
        · rename_i hcond
          refine hf_allWF_bind ⟨by simp [WFC, LockPt], fun _ _ => trivial⟩ fun r hr => ?_
          rw [lG, lawWith_call] at hr
          simp only [hostA, PMF.mem_support_map_iff] at hr
          obtain ⟨y, hy, rfl⟩ := hr
          obtain ⟨e, -⟩ := mem_ro Point.law hy
          have hd : y.2 (.g (.digest (List.ofFn tab ++ M))) = some y.1 := by rw [e]; simp
          refine hf_allWF_of_inv (hf_ok v y.1)
            (fun s' : SA St => s'.1 (.g (.digest (List.ofFn tab ++ M))) = some y.1 ∧ s'.2 = (ψs, φs))
            (fun c s' hc hs r' hr' => ?_) (fun c s' hc hs => ?_) _ ?_ ⟨hd, rfl⟩
          · have hnd : c.isDeal = false := by cases c <;> simp_all [hf_ok, LC.isDeal]
            obtain ⟨h1, h2⟩ := hf_hostA_keeps c hnd s' r' hr'
            exact ⟨h2 _ _ hs.1, h1.trans hs.2⟩
          · obtain ⟨s1, s2⟩ := s'
            obtain ⟨hs1, hs2⟩ := hs
            simp only at hs1 hs2
            subst hs2
            cases c with
            | pt z => cases z with
              | h x => trivial
              | g w => exact hf_lockB_false (by simpa [hf_ok] using hc)
            | named v' α' lab dig' i' =>
              simp only [hf_ok, decide_eq_true_eq] at hc
              obtain ⟨rfl, rfl, rfl, hs⟩ := hc
              refine ⟨⟨List.ofFn tab ++ M, hs1, ?_⟩, (fun h => by rw [hs] at h; cases h), (fun _ => rfl), hψ⟩
              rw [List.drop_left' (List.length_ofFn)]; exact hcond.2.1
            | _ => trivial
          · simp only [passesL, digest, challengeOf, lH, lG]
            repeat (first
              | exact hz_pure _ | exact hz_sample _
              | exact hz_call (by simp [hf_ok, hf_lockB, LLab.second])
              | refine hz_bind ?_ fun _ => ?_ | refine hz_each fun _ => ?_ | refine hz_map ?_
              | refine hz_ite ?_ ?_ | split)
        · trivial
      · trivial
    · trivial
  · trivial

/-! ## The named run of a finalize vote -/

/-- What a named call leaves: the tables and names only grow, marks, known parts and vectors stay, new reads are in
the span of the old, hits do not fall, and a collision stays. -/
def hf_Q (τ0 τ : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  ExtT τ0.1.T τ.1.T ∧ (∀ n x, τ0.1.TN n = some x → τ.1.TN n = some x) ∧ τ.1.marked = τ0.1.marked ∧
    τ.1.ψs = τ0.1.ψs ∧ τ.2.vec = τ0.2.vec ∧ (∀ w, ∀ r ∈ τ.2.seen w, r ∈ Lin.spanOf (τ0.2.seen w)) ∧
    (∀ w, τ0.2.hits w ≤ τ.2.hits w) ∧ (τ0.1.coll → τ.1.coll) ∧ (∀ w, ∀ r ∈ τ0.2.seen w, r ∈ τ.2.seen w)

theorem hf_Q_refl (τ : NB St × Lin.LState St.F (Free St) ℕ) : hf_Q τ τ :=
  ⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl, fun _ _ hr => Submodule.subset_span hr, fun _ => le_rfl, id,
    fun _ _ h => h⟩

theorem hf_spanOf_mono {l l' : List (Module.Dual St.F (Free St))} (h : ∀ r ∈ l', r ∈ Lin.spanOf l) :
    Lin.spanOf l' ≤ Lin.spanOf l := Submodule.span_le.2 fun r hr => h r hr

theorem hf_Q_trans {τ0 τ1 τ2 : NB St × Lin.LState St.F (Free St) ℕ} (h1 : hf_Q τ0 τ1) (h2 : hf_Q τ1 τ2) : hf_Q τ0 τ2 := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, k1, l1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, k2, l2⟩ := h2
  exact ⟨fun z x h => a2 z x (a1 z x h), fun n x h => b2 n x (b1 n x h), c2.trans c1, d2.trans d1, e2.trans e1,
    fun w r hr => hf_spanOf_mono (f1 w) (f2 w r hr), fun w => (g1 w).trans (g2 w), fun h => k2 (k1 h),
    fun w r hr => l2 w r (l1 w r hr)⟩

/-- A call of the named table at a point. -/
theorem hf_pt_Q (z : Point St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) τ).support, hf_Q τ r.2 := by
  intro r hr
  rw [both_inl] at hr
  simp only [hostNB, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split at hy
  · simp at hy; rw [hy]; exact hf_Q_refl _
  · rename_i hz
    simp only [PMF.mem_support_map_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact ⟨extends_update hz a, fun _ _ h => h, rfl, rfl, rfl, fun w r hr => Submodule.subset_span hr, fun _ => le_rfl,
      fun h => Or.inl h, fun _ _ h => h⟩

/-- The making of a name. -/
theorem hf_mk_Q (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) (copy : Option n.1.Ans) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName n v α copy)) : ON St _) τ).support,
      hf_Q τ r.2 ∧ (r.2.1.TN n).isSome := by
  intro r hr
  rw [both_inl] at hr
  simp only [hostNB, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have upd : ∀ x, τ.1.TN n = none → ∀ m y', τ.1.TN m = some y' → update τ.1.TN n (some x) m = some y' := by
    intro x h0 m y' hm
    by_cases e : m = n
    · subst e; rw [h0] at hm; cases hm
    · rw [update_of_ne e]; exact hm
  split at hy
  · rename_i a' v' α' h
    simp at hy; rw [hy]; exact ⟨hf_Q_refl _, by simp [h]⟩
  · rename_i h0
    split at hy
    · simp at hy; rw [hy]
      exact ⟨⟨fun _ _ h => h, upd _ h0, rfl, rfl, rfl, fun w r hr => Submodule.subset_span hr, fun _ => le_rfl, id,
        fun _ _ h => h⟩, by simp⟩
    · simp only [PMF.mem_support_map_iff] at hy
      obtain ⟨a, -, rfl⟩ := hy
      exact ⟨⟨fun _ _ h => h, upd _ h0, rfl, rfl, rfl, fun w r hr => Submodule.subset_span hr, fun _ => le_rfl,
        fun h => Or.inl h, fun _ _ h => h⟩, by simp⟩

/-- A read of a functional that the reads already span. -/
theorem hf_read_Q (v : ℕ) (k : Module.Dual St.F (Free St)) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hk : k ∈ Lin.spanOf (τ.2.seen v)) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inr (Lin.LCall.read v k)) : ON St _) τ).support, hf_Q τ r.2 := by
  intro r hr
  rw [both_inr] at hr
  simp only [Lin.lockHost, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split at hy
  · simp at hy; rw [hy]
    refine ⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl, fun w r hr => ?_, fun _ => le_rfl, id, fun w r hr => ?_⟩
    swap
    · simp only
      by_cases hw : w = v
      · subst hw; simp only [update_self, List.mem_cons]; exact Or.inr hr
      · rw [update_of_ne hw]; exact hr
    simp only at hr
    by_cases hw : w = v
    · subst hw; simp only [update_self, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hk
      · exact Submodule.subset_span hr
    · rw [update_of_ne hw] at hr; exact Submodule.subset_span hr
  · simp at hy; rw [hy]; exact hf_Q_refl _

theorem hf_span_Q (v : ℕ) (k : Module.Dual St.F (Free St)) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    lawWith (Lin.both (hostNB St)) (call (Sum.inr (Lin.LCall.span v k)) : ON St _) τ =
      PMF.pure (decide (k ∈ Lin.spanOf (τ.2.seen v)), τ) := by
  rw [both_inr]; simp only [Lin.lockHost, PMF.pure_map]

/-- **An honest named call** leaves what `hf_Q` says, and its name is made. -/
theorem hf_namedB_Q (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (namedB v α lab dig i) τ).support,
      hf_Q τ r.2 ∧ (r.2.1.TN (lab, dig, i)).isSome := by
  intro r hr
  unfold namedB at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
  split at hr
  · rename_i a v' α' hn
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨hf_Q_refl _, by simp [hn]⟩
  · split_ifs at hr with hz
    · exact hf_mk_Q (lab, dig, i) v α _ τ r hr
    · rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hr
      split_ifs at hr with hdet
      · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, hy, hr⟩ := hr
        have h1 := hf_read_Q v _ τ (by simpa using hdet) y hy
        obtain ⟨h2, h3⟩ := hf_mk_Q (lab, dig, i) v α _ y.2 r hr
        exact ⟨hf_Q_trans h1 h2, h3⟩
      · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, hy, hr⟩ := hr
        obtain ⟨g1, g2, g3, -, -⟩ := guesses_run v _ _ τ.1 _ τ.2 y hy
        have hm := hits_mono _ τ y hy
        have h1 : hf_Q τ y.2 := by
          obtain ⟨u, σ', ls'⟩ := y
          simp only at g1 g2 g3 hm ⊢
          subst g1
          exact ⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl, g2, fun w r hr => by rw [g3] at hr; exact Submodule.subset_span hr,
            hm, id, fun w r hr => by rw [g3]; exact hr⟩
        obtain ⟨h2, h3⟩ := hf_mk_Q (lab, dig, i) v α _ y.2 r hr
        exact ⟨hf_Q_trans h1 h2, h3⟩

/-- **The adversary's call at a lock point** leaves what `hf_Q` says, when its plain call does. -/
theorem hf_advNamed_Q (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (ord : ON St lab.Ans)
    (hord : ∀ τ' : NB St × Lin.LState St.F (Free St) ℕ, ∀ r ∈ (lawWith (Lin.both (hostNB St)) ord τ').support, hf_Q τ' r.2)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (advNamed lab dig i e ord) τ).support, hf_Q τ r.2 := by
  intro r hr
  unfold advNamed at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
  split at hr
  · exact hord τ r hr
  · rename_i a v α hn
    split_ifs at hr with hz he
    · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hf_Q_refl _
    · exact hord τ r hr
    · rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hr
      split_ifs at hr with hdet
      · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, hy, hr⟩ := hr
        have h1 := hf_read_Q v _ τ (by simpa using hdet) y hy
        split_ifs at hr
        · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact h1
        · exact hf_Q_trans h1 (hord _ r hr)
      · rw [lawWith_seq, lawWith_call, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, hy, hr⟩ := hr
        simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.mem_support_pure_iff] at hy
        have h1 : hf_Q τ y.2 := by
          rw [hy]
          refine ⟨fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl, fun _ _ hr => Submodule.subset_span hr, fun w => ?_, id,
            fun _ _ h => h⟩
          by_cases hw : w = v
          · subst hw; simp
          · simp [hw]
        exact hf_Q_trans h1 (hord _ r hr)

theorem hf_advB_Q (z : GIn St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (advB z) τ).support, hf_Q τ r.2 := by
  cases z with
  | tag dig b i j e => exact hf_advNamed_Q (.tag b j) dig i e _ (fun τ' => hf_pt_Q (.g (.tag dig b i j e)) τ') τ
  | check dig i e =>
    intro r hr
    simp only [advB] at hr
    rw [lawWith_seq, both_inl] at hr
    simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
    split at hr
    · rename_i v α h1 h2 h3
      split_ifs at hr with hψ
      · exact hf_pt_Q (.g (.check dig i e)) (τ.1, τ.2) r hr
      · rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hr
        split_ifs at hr with hdet
        · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
          obtain ⟨y, hy, hr⟩ := hr
          have h1 := hf_read_Q v _ τ (by simpa using hdet) y hy
          split_ifs at hr
          · exact hf_Q_trans h1 (hf_mk_Q (.check, dig, i) v α _ y.2 r hr).1
          · exact hf_Q_trans h1 (hf_pt_Q (.g (.check dig i e)) y.2 r hr)
        · exact hf_pt_Q (.g (.check dig i e)) (τ.1, τ.2) r hr
    · exact hf_advNamed_Q .check dig i e _ (fun τ' => hf_pt_Q (.g (.check dig i e)) τ') τ r hr
  | key dig i e => exact hf_advNamed_Q .key dig i e _ (fun τ' => hf_pt_Q (.g (.key dig i e)) τ') τ
  | pad dig i e => exact hf_advNamed_Q .pad dig i e _ (fun τ' => hf_pt_Q (.g (.pad dig i e)) τ') τ
  | table ex es => exact hf_pt_Q (.g (.table ex es)) τ
  | digest b => exact hf_pt_Q (.g (.digest b)) τ
  | mult d => exact hf_pt_Q (.g (.mult d)) τ
  | salt d φq => exact hf_pt_Q (.g (.salt d φq)) τ

/-- The lock calls of a finalize vote before its row: plain, adversary and named calls. -/
def hf_quiet : LC St → Bool | .pt _ => true | .adv _ => true | .named .. => true | _ => false

theorem hf_runN_Q (c : LC St) (hc : hf_quiet c = true) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (runN c τ).support, hf_Q τ r.2 := by
  cases c with
  | pt z => exact hf_pt_Q z τ
  | adv z => exact hf_advB_Q z τ
  | named v α lab dig i => exact fun r hr => (hf_namedB_Q v α lab dig i τ r hr).1
  | _ => simp [hf_quiet] at hc

/-- **A run of quiet lock calls** leaves what `hf_Q` says. -/
theorem hf_run_Q {β : Type} (p : OL St β) (hp : p.Calls (fun c => !hf_quiet c) 0) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (p.via tB) τ).support, hf_Q τ r.2 := by
  rw [lawWith_via]
  exact lawWith_inv_ok hf_quiet (hf_Q τ) (fun c t hc ht r hr => hf_Q_trans ht (hf_runN_Q c hc t r hr)) p hp (hf_Q_refl τ)

theorem hf_seen_mono {s : State St} {T T' : PTab St} (hE : ExtT T T') (v : ℕ) : Seen s T v ⊆ Seen s T' v := by
  intro r hr
  rcases hr with (⟨i, M, dig, c, α, hi, hv, hm, rfl⟩ | ⟨dig, α, hD, hm, rfl⟩) | ⟨i, M, hi, hv, rfl⟩
  · exact Or.inl (Or.inl ⟨i, M, dig, c, α, hi, hv, hE _ _ hm, rfl⟩)
  · exact Or.inl (Or.inr ⟨dig, α, hD, hE _ _ hm, rfl⟩)
  · exact Or.inr ⟨i, M, hi, hv, rfl⟩

/-- A run of `hostA` with no deal keeps the parts and only adds to the table. -/
theorem hf_hostA_run {β : Type} (p : OL St β) (hp : p.Calls LC.isDeal 0) (σA : SA St) :
    ∀ r ∈ (lawWith (hostA St) p σA).support, r.2.2 = σA.2 ∧ ExtT σA.1 r.2.1 := by
  refine lawWith_inv_ok (fun c => !c.isDeal) (fun s : SA St => s.2 = σA.2 ∧ ExtT σA.1 s.1)
    (fun c s hc hs r hr => ?_) p (by simpa using hp) ⟨rfl, fun _ _ h => h⟩
  have hnd : c.isDeal = false := by simpa using hc
  obtain ⟨h1, h2⟩ := hf_hostA_keeps c hnd s r hr
  exact ⟨h1.trans hs.1, fun z b hz => h2 z b (hs.2 z b hz)⟩

/-- The tail of a finalize vote whose checks pass. -/
def hf_tail (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) : OL St (Option (Vote3 St) × State St) := do
  let salt ← lG (.salt dig φ)
  let mu ← digest lH (PK.of a k.t) (Core.formatted salt (St.body M))
  let (_, c) ← challengeOf lH mu w1
  let tags ← each St.N fun j => call (LC.named v 0 (.tag true j) dig i)
  let check ← call (LC.named v 0 .key dig i)
  let pad ← call (LC.named v 0 .pad dig i)
  let L ← call (LC.rowVal v true 0 i)
  let share := rot ng (shareOf (modq ny.1) ncoins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i))
  pure (some ⟨fun b => P 3 (St.x i) b + Zc (St.x i) * Zc b * L, tags, check, share + pad⟩,
    { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })

/-- The tail's part before the pad. -/
def hf_pre (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (k : Key St)
    (w1 : Vec 6 (ZMod 16)) (dig : Dig) : OL St ((Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) := do
  let salt ← lG (.salt dig φ)
  let mu ← digest lH (PK.of a k.t) (Core.formatted salt (St.body M))
  let (_, c) ← challengeOf lH mu w1
  let tags ← each St.N fun j => call (LC.named v 0 (.tag true j) dig i)
  let check ← call (LC.named v 0 .key dig i)
  pure (c, tags, check)

/-- The tail's pad, row and vote. -/
def hf_end (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (P : Fin 4 → St.F → St.F → St.F) (k : Key St)
    (ny : Pair) (ng : ZMod 512) (ncoins : St.C → Share St) (dig : Dig)
    (x : (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) : OL St (Option (Vote3 St) × State St) := do
  let pad ← call (LC.named v 0 .pad dig i)
  let L ← call (LC.rowVal v true 0 i)
  let share := rot ng (shareOf (modq ny.1) ncoins i) + scale x.1 (rot k.r (shareOf (modq k.s.1) k.coins i))
  pure (some ⟨fun b => P 3 (St.x i) b + Zc (St.x i) * Zc b * L, x.2.1, x.2.2, share + pad⟩,
    { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })

/-- The main branch of a finalize vote. -/
def hf_main (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (P : Fin 4 → St.F → St.F → St.F) (k : Key St)
    (tab : Dig) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512) (ncoins : St.C → Share St) :
    OL St (Option (Vote3 St) × State St) := do
  let dig ← lG (.digest (List.ofFn tab ++ M))
  let ok ← passesL s v M dig φ listed chks
  if ok then hf_tail a s i v M φ P k w1 ny ng ncoins dig else pure (none, s)

theorem hf_tail_split (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) :
    hf_tail a s i v M φ P k w1 ny ng ncoins dig = hf_pre a i v M φ k w1 dig >>= hf_end s i v M P k ny ng ncoins dig := by
  simp only [hf_tail, hf_pre, hf_end, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]

/-- **The shape of a finalize vote**: refused at once, or its main branch under its conditions. -/
theorem hf_prog (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : State St) :
    stepL St a (.finalize i v M φ listed chks) s = pure (none, s) ∨
      ∃ P k tab ent n w1 ny ng ncoins, s.locks v = some P ∧ s.keys (v / St.L) = some k ∧
        s.tabs i (v / St.L) = some (tab, ent) ∧ entAt ent v = some (n, w1) ∧
        s.nonces (v / St.L) n = some ⟨ny, ng, ncoins⟩ ∧ i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none ∧
        stepL St a (.finalize i v M φ listed chks) s = hf_main a s i v M φ listed chks P k tab w1 ny ng ncoins := by
  simp only [stepL]
  split
  · rename_i P k tab ent hP hk ht
    split
    · rename_i n w1 he
      split
      · rename_i ny ng ncoins hn
        split_ifs with hc
        · exact Or.inr ⟨P, k, tab, ent, n, w1, ny, ng, ncoins, hP, hk, ht, he, hn, hc.1, hc.2.1, hc.2.2, rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- The named calls that make no name. -/
def hf_noMk : ZB St ⊕ Lin.LCall St.F (Free St) ℕ → Bool | .inl (.mkName ..) => false | _ => true

theorem hf_noMk_TN {β : Type} (p : ON St β) (hp : p.Calls (fun c => !hf_noMk c) 0) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, r.2.1.TN = τ.1.TN := by
  refine lawWith_inv_ok hf_noMk (fun t : NB St × Lin.LState St.F (Free St) ℕ => t.1.TN = τ.1.TN)
    (fun c t hc ht r hr => ?_) p hp rfl
  rcases c with c | c
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | snap => simp [hostNB] at hy; rw [hy]; exact ht
    | pt z =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; rw [hy]; exact ht
      · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; exact ht
    | mkName n v α copy => simp [hf_noMk] at hc
    | mark ms => simp [hostNB] at hy; rw [hy]; exact ht
    | dealK v ψ => simp [hostNB] at hy; rw [hy]; exact ht
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; exact ht

/-- The named calls that make no pad name. -/
def hf_noPadMk : ZB St ⊕ Lin.LCall St.F (Free St) ℕ → Bool | .inl (.mkName (.pad, _, _) ..) => false | _ => true

theorem hf_advB_noPadMk (z : GIn St) : (advB (St := St) z).Calls (fun c => !hf_noPadMk c) 0 := by
  cases z <;> simp only [advB, advNamed] <;>
    repeat (first
      | exact hz_pure _ | exact hz_sample _
      | exact hz_call (by simp [hf_noPadMk])
      | refine hz_bind ?_ fun _ => ?_ | refine hz_ite ?_ ?_ | split)

theorem hf_noPadMk_TN {β : Type} (p : ON St β) (hp : p.Calls (fun c => !hf_noPadMk c) 0)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, ∀ dig i, r.2.1.TN (.pad, dig, i) = τ.1.TN (.pad, dig, i) := by
  refine lawWith_inv_ok hf_noPadMk
    (fun t : NB St × Lin.LState St.F (Free St) ℕ => ∀ dig i, t.1.TN (.pad, dig, i) = τ.1.TN (.pad, dig, i))
    (fun c t hc ht r hr dig i => ?_) p hp fun _ _ => rfl
  rw [← ht dig i]
  rcases c with c | c
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | snap => simp [hostNB] at hy; rw [hy]
    | pt z =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; rw [hy]
      · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; rfl
    | mkName n v α copy =>
      obtain ⟨lab, d, j⟩ := n
      have hne : ((LLab.pad : LLab St), dig, i) ≠ (lab, d, j) := by
        rintro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -, -⟩ := e; simp [hf_noPadMk] at hc
      simp only [hostNB] at hy
      split at hy
      · simp at hy; rw [hy]
      · split at hy
        · simp at hy; rw [hy]; simp [update_of_ne hne]
        · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; simp [update_of_ne hne]
    | mark ms => simp [hostNB] at hy; rw [hy]
    | dealK v ψ => simp [hostNB] at hy; rw [hy]
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; rfl

theorem hf_tail_some (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) :
    Leaves (fun r => r.1.isSome ∧ r.2 = { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })
      (hf_tail a s i v M φ P k w1 ny ng ncoins dig) := by
  simp only [hf_tail, digest, challengeOf, lH, lG]
  repeat (first | exact ⟨rfl, rfl⟩ | (refine leaves_pure ?_) | (refine leaves_bind_all _ fun _ => ?_) | split)

theorem hf_passes_quiet (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    (passesL s v M dig φ listed chks).Calls (fun c => !hf_quiet c) 0 := by
  simp only [passesL]
  repeat (first
    | exact hz_pure _
    | exact hz_call (by simp [hf_quiet])
    | refine hz_bind ?_ fun _ => ?_
    | refine hz_each fun _ => ?_)

/-- **A pad point already in the table is a hit**: the pad's name is new, the second lock's key is not in the span of
the reads, and the pad point is among the points guessed. -/
theorem hf_pad_hit (v : ℕ) (dig : Dig) (i : Fin St.N) (ψ : Known St) (φv : Free St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) (hTN : τ.1.TN (.pad, dig, i) = none) (hψ : τ.1.ψs v = some ψ)
    (hvec : τ.2.vec v = some φv) (hzc : zcOf (St := St) .pad i ≠ 0)
    (hdet : sndFun 0 ∉ Lin.spanOf (τ.2.seen v))
    (hT : τ.1.T (.g (.pad dig i (elemOf ψ φv true 0 0 i))) ≠ none) :
    ∀ y ∈ (lawWith (Lin.both (hostNB St)) (namedB v 0 .pad dig i) τ).support, 0 < y.2.2.hits v := by
  intro y hy
  unfold namedB at hy
  rw [lawWith_seq, both_inl] at hy
  simp only [hostNB, PMF.pure_map, PMF.pure_bind, hTN] at hy
  simp only [hzc, if_false] at hy
  rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hy
  have hk : lockFun (St := St) (LLab.pad : LLab St).second 0 (ptOf (LLab.pad : LLab St).at) = sndFun 0 := by
    simp [lockFun, LLab.second, LLab.at, ptOf]
  rw [if_neg (by rw [hk]; simpa using hdet)] at hy
  rw [lawWith_seq, PMF.mem_support_bind_iff] at hy
  obtain ⟨z, hz, hy⟩ := hy
  have hsplit : elemOf ψ φv true 0 0 i = knownOf τ.1 v .pad 0 i + zcOf .pad i * sndFun 0 φv := by
    simp only [elemOf, knownOf, hψ, LLab.second, LLab.at, ptOf, zcOf, if_true, second_full, map_zero, mul_zero, add_zero]
  obtain ⟨-, -, -, h4, -⟩ := guesses_run v _ _ τ.1 _ τ.2 z hz
  have hpos : 0 < z.2.2.hits v := h4 ⟨elemOf ψ φv true 0 0 i, by
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, nameCopy_eq]
      exact Option.ne_none_iff_isSome.1 hT, ⟨φv, hvec, by rw [hk]; exact hdet, by
        rw [hk, hsplit]; field_simp; ring⟩⟩
  exact lt_of_lt_of_le hpos (hits_mono _ z.2 y hy v)

/-- The named run of the tail's pad, row and vote: the pad's named call, then a read of the second lock's row. -/
theorem hf_end_run (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (P : Fin 4 → St.F → St.F → St.F) (k : Key St)
    (ny : Pair) (ng : ZMod 512) (ncoins : St.C → Share St) (dig : Dig)
    (x : (Fin 256 → ℤ) × (Fin St.N → St.Tag) × (Fin 24 → Fin 256)) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r' ∈ (lawWith (Lin.both (hostNB St)) ((hf_end s i v M P k ny ng ncoins dig x).via tB) τ).support,
      ∃ yq ∈ (lawWith (Lin.both (hostNB St)) (namedB v 0 .pad dig i) τ).support, r'.2.1 = yq.2.1 ∧
        r'.2.2.vec = yq.2.2.vec ∧ r'.2.2.hits = yq.2.2.hits ∧
        (∀ w, ∀ r ∈ r'.2.2.seen w, r ∈ yq.2.2.seen w ∨ (w = v ∧ r = sndFun (St.x i))) ∧
        (∀ w, ∀ r ∈ yq.2.2.seen w, r ∈ r'.2.2.seen w) := by
  intro r' hr'
  simp only [hf_end, via_bind, via_call, via_pure] at hr'
  rw [mem_lawWith_seq] at hr'
  obtain ⟨yq, hyq, hr'⟩ := hr'
  rw [mem_lawWith_seq] at hr'
  obtain ⟨yl, hyl, hr'⟩ := hr'
  simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr'
  subst hr'
  refine ⟨yq, hyq, ?_⟩
  simp only [tB] at hyl
  rw [both_inr] at hyl
  simp only [Lin.lockHost, PMF.mem_support_map_iff] at hyl
  obtain ⟨z, hz, rfl⟩ := hyl
  split at hz
  · simp only [PMF.mem_support_pure_iff] at hz; subst hz
    refine ⟨rfl, rfl, rfl, fun w r hr => ?_, fun w r hr => ?_⟩
    · simp only at hr
      by_cases hw : w = v
      · subst hw; simp only [update_self, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact Or.inr ⟨rfl, by simp [lockFun, sndFun]⟩
        · exact Or.inl hr
      · rw [update_of_ne hw] at hr; exact Or.inl hr
    · simp only
      by_cases hw : w = v
      · subst hw; simp only [update_self, List.mem_cons]; exact Or.inr hr
      · rw [update_of_ne hw]; exact hr
  · simp only [PMF.mem_support_pure_iff] at hz; subst hz
    exact ⟨rfl, rfl, rfl, fun w r hr => Or.inl hr, fun w r hr => hr⟩

/-- The lock calls that make no pad name: plain and adversary calls, and named calls of other kinds. -/
def hf_noPadC : LC St → Bool
  | .pt _ => true | .adv _ => true | .named _ _ .pad _ _ => false | .named .. => true | _ => false

theorem hf_noPad_keep {β : Type} (p : OL St β) (hp : p.Calls (fun c => !hf_noPadC c) 0)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (p.via tB) τ).support, ∀ dig i, r.2.1.TN (.pad, dig, i) = τ.1.TN (.pad, dig, i) := by
  rw [lawWith_via]
  refine lawWith_inv_ok hf_noPadC
    (fun t : NB St × Lin.LState St.F (Free St) ℕ => ∀ dig i, t.1.TN (.pad, dig, i) = τ.1.TN (.pad, dig, i))
    (fun c t hc ht r hr dig i => ?_) p hp fun _ _ => rfl
  rw [← ht dig i]
  cases c with
  | pt z => rw [hf_noMk_TN (tB (.pt z)) (hz_call (x := Sum.inl (ZB.pt z)) (by simp [hf_noMk])) t r hr]
  | adv z => rw [hf_noPadMk_TN _ (hf_advB_noPadMk z) t r hr dig i]
  | named v α lab dig' i' =>
    have hlab : lab ≠ .pad := by rintro rfl; simp [hf_noPadC] at hc
    -- the named call makes only its own name
    simp only [tB] at hr
    unfold namedB at hr
    rw [lawWith_seq, both_inl] at hr
    simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
    have hne : ((LLab.pad : LLab St), dig, i) ≠ (lab, dig', i') := fun e => hlab (by simp only [Prod.mk.injEq] at e; exact e.1.symm)
    have mk : ∀ (c : Option lab.Ans) (t' : NB St × Lin.LState St.F (Free St) ℕ),
        ∀ y ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName (lab, dig', i') v α c)) : ON St _) t').support,
          y.2.1.TN (.pad, dig, i) = t'.1.TN (.pad, dig, i) := by
      intro c t' y hy
      rw [both_inl] at hy
      simp only [hostNB, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      split at hz
      · simp at hz; rw [hz]
      · split at hz
        · simp at hz; rw [hz]; simp [update_of_ne hne]
        · simp only [PMF.mem_support_map_iff] at hz; obtain ⟨a, -, rfl⟩ := hz; simp [update_of_ne hne]
    split at hr
    · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; rfl
    · split_ifs at hr with hz
      · exact mk _ t r hr
      · rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hr
        split_ifs at hr with hdet
        · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
          obtain ⟨y, hy, hr⟩ := hr
          rw [mk _ _ r hr]
          rw [both_inr] at hy
          simp only [Lin.lockHost, PMF.mem_support_map_iff] at hy
          obtain ⟨z, -, rfl⟩ := hy; rfl
        · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
          obtain ⟨y, hy, hr⟩ := hr
          rw [mk _ _ r hr]
          obtain ⟨h1, -⟩ := guesses_run v _ _ t.1 _ t.2 y hy
          rw [h1]
  | _ => simp [hf_noPadC] at hc

/-- The lock calls that make no check name: plain calls, and named calls of other kinds. -/
def hf_noChkC : LC St → Bool
  | .pt _ => true | .named _ _ .check _ _ => false | .named .. => true | _ => false

theorem hf_noChk_keep {β : Type} (p : OL St β) (hp : p.Calls (fun c => !hf_noChkC c) 0)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (p.via tB) τ).support, ∀ dig i, r.2.1.TN (.check, dig, i) = τ.1.TN (.check, dig, i) := by
  rw [lawWith_via]
  refine lawWith_inv_ok hf_noChkC
    (fun t : NB St × Lin.LState St.F (Free St) ℕ => ∀ dig i, t.1.TN (.check, dig, i) = τ.1.TN (.check, dig, i))
    (fun c t hc ht r hr dig i => ?_) p hp fun _ _ => rfl
  rw [← ht dig i]
  cases c with
  | pt z => rw [hf_noMk_TN (tB (.pt z)) (hz_call (x := Sum.inl (ZB.pt z)) (by simp [hf_noMk])) t r hr]
  | named v α lab dig' i' =>
    have hlab : lab ≠ .check := by rintro rfl; simp [hf_noChkC] at hc
    -- the named call makes only its own name
    simp only [tB] at hr
    unfold namedB at hr
    rw [lawWith_seq, both_inl] at hr
    simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
    have hne : ((LLab.check : LLab St), dig, i) ≠ (lab, dig', i') := fun e => hlab (by simp only [Prod.mk.injEq] at e; exact e.1.symm)
    have mk : ∀ (c : Option lab.Ans) (t' : NB St × Lin.LState St.F (Free St) ℕ),
        ∀ y ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName (lab, dig', i') v α c)) : ON St _) t').support,
          y.2.1.TN (.check, dig, i) = t'.1.TN (.check, dig, i) := by
      intro c t' y hy
      rw [both_inl] at hy
      simp only [hostNB, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      split at hz
      · simp at hz; rw [hz]
      · split at hz
        · simp at hz; rw [hz]; simp [update_of_ne hne]
        · simp only [PMF.mem_support_map_iff] at hz; obtain ⟨a, -, rfl⟩ := hz; simp [update_of_ne hne]
    split at hr
    · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; rfl
    · split_ifs at hr with hz
      · exact mk _ t r hr
      · rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hr
        split_ifs at hr with hdet
        · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
          obtain ⟨y, hy, hr⟩ := hr
          rw [mk _ _ r hr]
          rw [both_inr] at hy
          simp only [Lin.lockHost, PMF.mem_support_map_iff] at hy
          obtain ⟨z, -, rfl⟩ := hy; rfl
        · rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
          obtain ⟨y, hy, hr⟩ := hr
          rw [mk _ _ r hr]
          obtain ⟨h1, -⟩ := guesses_run v _ _ t.1 _ t.2 y hy
          rw [h1]
  | _ => simp [hf_noChkC] at hc

/-- What a passing check of a notarization says of the honest listed parties. -/
theorem hf_passes_val {σ' : Type} (h : (c : LC St) → σ' → PMF (c.Reply × σ')) (s : State St) (v : ℕ) (M : Bytes)
    (dig : Dig) (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (t : σ') :
    ∀ y ∈ (lawWith h (passesL s v M dig φ listed chks) t).support, y.1 →
      listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j) := by
  intro y hy hok
  have := lawWith_leaves (P := fun p : Prop => p → listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j))
    (by
      simp only [passesL]
      exact leaves_bind_all _ fun ok => leaves_pure fun h => ⟨h.1, h.2.2⟩) t y hy
  exact this hok

theorem hf_Zc_ne (hV : St.Valid) {i : Fin St.N} (hi : i ∉ St.C) : Zc (St := St) (St.x i) ≠ 0 := by
  simp only [Zc, Locks.Z]
  rw [Finset.prod_ne_zero_iff]
  intro c hc e
  have : St.x i = St.x c := sub_eq_zero.1 e
  have := hV.2.2.1 this
  subst this; exact hi hc

/-- Two sets of `D` honest parties meet. -/
theorem hf_meet (hV : St.Valid) {A B : Finset (Fin St.N)} (hA : ∀ i ∈ A, i ∉ St.C) (hB : ∀ i ∈ B, i ∉ St.C)
    (hcA : St.D ≤ A.card) (hcB : St.D ≤ B.card) : (A ∩ B).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hu : (A ∪ B).card = A.card + B.card := by rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 h)]
  have hs : A ∪ B ⊆ univ.filter fun i : Fin St.N => i ∉ St.C := fun i hi => by
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.1 hi with h | h
    · exact hA i h
    · exact hB i h
  have h1 := card_le_card hs
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin St.N))) (fun i => i ∈ St.C)
  have h3 : (univ.filter fun i : Fin St.N => i ∈ St.C) = St.C := by ext; simp
  rw [h3, card_univ, Fintype.card_fin, hV.2.1] at h2
  have h4 := hV.1
  simp only [Setting.D] at hcA hcB
  omega

theorem hf_pre_quiet (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (k : Key St)
    (w1 : Vec 6 (ZMod 16)) (dig : Dig) : (hf_pre a i v M φ k w1 dig).Calls (fun c => !hf_quiet c) 0 := by
  simp only [hf_pre, digest, challengeOf, lH, lG]
  repeat (first
    | exact hz_pure _
    | exact hz_call (by simp [hf_quiet])
    | refine hz_bind ?_ fun _ => ?_
    | refine hz_each fun _ => ?_
    | split)

theorem hf_pre_noPad (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (k : Key St)
    (w1 : Vec 6 (ZMod 16)) (dig : Dig) : (hf_pre a i v M φ k w1 dig).Calls (fun c => !hf_noPadC c) 0 := by
  simp only [hf_pre, digest, challengeOf, lH, lG]
  repeat (first
    | exact hz_pure _
    | exact hz_call (by simp [hf_noPadC])
    | refine hz_bind ?_ fun _ => ?_
    | refine hz_each fun _ => ?_
    | split)

theorem hf_passes_noPad (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    (passesL s v M dig φ listed chks).Calls (fun c => !hf_noPadC c) 0 := by
  simp only [passesL]
  repeat (first
    | exact hz_pure _
    | exact hz_call (by simp [hf_noPadC])
    | refine hz_bind ?_ fun _ => ?_
    | refine hz_each fun _ => ?_)

/-- The named table holds the answer of a plain call. -/
theorem hf_pt_holds (z : Point St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) ((call (LC.pt z) : OL St _).via tB) τ).support, r.2.1.T z = some r.1 := by
  intro r hr
  rw [via_call] at hr
  simp only [tB] at hr
  rw [both_inl] at hr
  simp only [hostNB, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split at hy
  · rename_i a h; simp at hy; rw [hy]; exact h
  · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; simp

/-! ## The coupling in stages -/

/-- A plain call leaves the names, marks, known parts and the lock as they are. -/
theorem hf_pt_same (z : Point St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) ((call (LC.pt z) : OL St _).via tB) τ).support,
      r.2.1.TN = τ.1.TN ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2 = τ.2 := by
  intro r hr
  rw [via_call] at hr
  simp only [tB] at hr
  rw [both_inl] at hr
  simp only [hostNB, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split at hy
  · simp at hy; rw [hy]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The relation kept through the calls before the tail: the coupling's relation with the facts, the game's parts,
a growing table, and what the named calls leave. -/
def hf_R (sL : State St) (σ0 : SA St) (τ0 : NB St × Lin.LState St.F (Free St) ℕ) (σA : SA St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  RelC σA τ ∧ MInv sL σA τ ∧ σA.2 = σ0.2 ∧ ExtT σ0.1 σA.1 ∧ hf_Q τ0 τ ∧
    ∀ dig i, τ.1.TN (.pad, dig, i) = τ0.1.TN (.pad, dig, i)

/-- **The digest's call**, with the facts kept. -/
theorem hf_stage_digest (hV : St.Valid) (sL : State St) (b : Bytes) (σA : SA St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) (hI : MInv sL σA τ) :
    Coupled (fun y y' => (y.1 = y'.1 ∧ hf_R sL σA τ y.2 y'.2 ∧ y.2.1 (.g (.digest b)) = some y.1) ∨ BadT y'.2) 1 0
      (lawWith (hostA St) (lG (.digest b)) σA) (lawWith (Lin.both (hostNB St)) ((lG (.digest b)).via tB) τ) := by
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  obtain ⟨T, ψs, φs⟩ := σA
  have c : Coupled (fun r r' => (r.1 = r'.1 ∧ RelC r.2 r'.2) ∨ BadT r'.2) 1 0
      (lawWith (hostA St) (lG (.digest b)) (T, ψs, φs)) (lawWith (Lin.both (hostNB St)) ((lG (.digest b)).via tB) τ) := by
    rw [lG, lawWith_call, via_call]
    exact stepC_pt (.g (.digest b)) _ τ hR (by simp [WFC, LockPt])
  refine coupled_support c fun y hy y' hy' h => ?_
  rcases h with ⟨e1, e2⟩ | hb
  · refine Or.inl ⟨e1, ⟨e2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [lG, lawWith_call] at hy
      simp only [hostA, PMF.mem_support_map_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨ex, hv⟩ := mem_ro Point.law hx
      obtain ⟨s1, s2, s3, s4⟩ := hf_pt_same (.g (.digest b)) τ y' hy'
      refine minv_mono hI rfl rfl rfl rfl (fun z c hz => ?_) s1 s2 (by rw [s4]) hD1 (fun dig j e => ?_)
        (fun n a v α hn => (hR.wf n a v α hn).2.2.2)
      · rw [ex]; by_cases hzz : z = .g (.digest b)
        · subst hzz; rw [hv c hz]; simp
        · rw [update_of_ne hzz]; exact hz
      · rw [ex, update_of_ne (by simp)]
    · rw [lG, lawWith_call] at hy
      simp only [hostA, PMF.mem_support_map_iff] at hy
      obtain ⟨x, -, rfl⟩ := hy; rfl
    · exact (hf_hostA_run (lG (.digest b)) (hz_call (x := LC.pt (.g (.digest b))) (by simp [LC.isDeal])) _ y hy).2
    · exact hf_run_Q (lG (.digest b)) (hz_call (x := LC.pt (.g (.digest b))) (by simp [hf_quiet])) τ y' hy'
    · exact hf_noPad_keep (lG (.digest b)) (hz_call (x := LC.pt (.g (.digest b))) (by simp [hf_noPadC])) τ y' hy'
    · rw [lG, lawWith_call] at hy
      simp only [hostA, PMF.mem_support_map_iff] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨ex, -⟩ := mem_ro Point.law hx
      simp only; rw [ex]; simp
  · exact Or.inr hb

/-- `hostA` holds the answer of the adversary's call, and only adds to the table. -/
theorem hf_adv_holds (z : GIn St) (σA : SA St) :
    ∀ r ∈ (hostA St (.adv z) σA).support, r.2.1 (.g z) = some r.1 ∧ ExtT σA.1 r.2.1 ∧ r.2.2 = σA.2 := by
  obtain ⟨T, ψs, φs⟩ := σA
  intro r hr
  simp only [hostA, PMF.mem_support_map_iff] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  obtain ⟨ex, hv⟩ := mem_ro Point.law hx
  refine ⟨by simp only; rw [ex]; simp, fun y b hy => ?_, rfl⟩
  simp only; rw [ex]
  by_cases hyz : y = .g z
  · subst hyz; rw [hv b hy]; simp
  · rw [update_of_ne hyz]; exact hy

/-- The checks' answers stay in the table: where a check matches, the table holds the listed check there. -/
theorem hf_each_chk (dig : Dig) (e : Fin St.N → St.F) (chks : Fin St.N → Fin 32 → Fin 256) :
    ∀ (m : ℕ) (off : Fin m → Fin St.N) (σA : SA St),
      ∀ y ∈ (lawWith (hostA St) (each m fun j => do
          let h ← call (LC.adv (.check dig (off j) (e (off j))))
          pure (chks (off j) = h)) σA).support,
        ExtT σA.1 y.2.1 ∧ y.2.2 = σA.2 ∧
          ∀ j, y.1 j → y.2.1 (.g (.check dig (off j) (e (off j)))) = some (chks (off j))
  | 0, off, σA, y, hy => by
    simp only [each, lawWith_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨fun _ _ h => h, rfl, fun j => j.elim0⟩
  | m + 1, off, σA, y, hy => by
    simp only [each] at hy
    rw [mem_lawWith_seq] at hy
    obtain ⟨a, ha, hy⟩ := hy
    rw [mem_lawWith_seq] at ha
    obtain ⟨h0, hh0, ha⟩ := ha
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at ha
    subst ha
    rw [lawWith_call] at hh0
    obtain ⟨k1, k2, k3⟩ := hf_adv_holds _ σA h0 hh0
    rw [mem_lawWith_seq] at hy
    obtain ⟨w, hw, hy⟩ := hy
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    obtain ⟨i1, i2, i3⟩ := hf_each_chk dig e chks m (fun j => off j.succ) h0.2 w hw
    refine ⟨fun z b hz => i1 z b (k2 z b hz), i2.trans k3, fun j hj => ?_⟩
    refine Fin.cases (fun hj => ?_) (fun j' hj => ?_) j hj
    · simp only [Fin.cons_zero] at hj
      exact i1 _ _ (by rw [k1, hj])
    · simp only [Fin.cons_succ] at hj
      exact i3 j' hj

/-- **What passing checks leave in the table**: the listed checks at the listed parties' points of `φ`. -/
theorem hf_passes_ans (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (σA : SA St) :
    ∀ y ∈ (lawWith (hostA St) (passesL s v M dig φ listed chks) σA).support, ExtT σA.1 y.2.1 ∧ y.2.2 = σA.2 ∧
      (y.1 → ∀ j ∈ listed, y.2.1 (.g (.check dig j (Locks.evalRow φ (St.x j)))) = some (chks j)) := by
  intro y hy
  simp only [passesL] at hy
  rw [mem_lawWith_seq] at hy
  obtain ⟨w, hw, hy⟩ := hy
  simp only [lawWith_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  obtain ⟨i1, i2, i3⟩ := hf_each_chk dig (fun j => Locks.evalRow φ (St.x j)) chks St.N id σA w hw
  exact ⟨i1, i2, fun h j hj => i3 j (h.2.1 j hj)⟩

/-- The adversary's calls. -/
def hf_isAdv : LC St → Bool | .adv _ => true | _ => false

theorem hf_passes_adv (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    (passesL s v M dig φ listed chks).Calls (fun c => !hf_isAdv c) 0 := by
  simp only [passesL]
  repeat (first
    | exact hz_pure _
    | exact hz_call (by simp [hf_isAdv])
    | refine hz_bind ?_ fun _ => ?_
    | refine hz_each fun _ => ?_)

/-- **The checks of a finalize vote**, coupled with the facts kept, and what passing checks say. -/
theorem hf_stage_passes (hV : St.Valid) (sL : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (σ0 : SA St)
    (τ0 : NB St × Lin.LState St.F (Free St) ℕ) (σA : SA St) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (h : hf_R sL σ0 τ0 σA τ) :
    Coupled (fun y y' => (y.1 = y'.1 ∧ hf_R sL σ0 τ0 y.2 y'.2 ∧ ExtT σA.1 y.2.1 ∧
        (y.1 → (listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → sL.v1 j v = some (M, dig, chks j)) ∧
          ∀ j ∈ listed, y.2.1 (.g (.check dig j (Locks.evalRow φ (St.x j)))) = some (chks j))) ∨ BadT y'.2) 1 0
      (lawWith (hostA St) (passesL sL v M dig φ listed chks) σA)
      (lawWith (Lin.both (hostNB St)) ((passesL sL v M dig φ listed chks).via tB) τ) := by
  have step : ∀ (c : LC St) (s : SA St) (t : NB St × Lin.LState St.F (Free St) ℕ), hf_R sL σ0 τ0 s t → ¬ BadT t →
      hf_isAdv c = true →
      Coupled (fun r r' => (r.1 = r'.1 ∧ hf_R sL σ0 τ0 r.2 r'.2) ∨ BadT r'.2) 1 0 (hostA St c s) (runN c t) := by
    intro c s t hs hb hc
    cases c with
    | adv z =>
      refine coupled_support (stepC_adv z s t hs.1) fun r hr r' hr' hh => ?_
      rcases hh with ⟨e1, e2⟩ | hbad
      · by_cases hbad : BadT r'.2
        · exact Or.inr hbad
        · obtain ⟨k1, k2, k3⟩ := hf_adv_holds z s r hr
          refine Or.inl ⟨e1, e2, minv_adv hV z sL s t hs.2.1 hs.1 hb r hr r' hr' e1 e2 hbad, k3.trans hs.2.2.1,
            fun y b hy => k2 y b (hs.2.2.2.1 y b hy), hf_Q_trans hs.2.2.2.2.1 (hf_advB_Q z t r' hr'),
            fun d j => (hf_noPadMk_TN _ (hf_advB_noPadMk z) t r' hr' d j).trans (hs.2.2.2.2.2 d j)⟩
      · exact Or.inr hbad
    | _ => simp [hf_isAdv] at hc
  have c := coupled_run_bad_wf (hf_R sL σ0 τ0) BadT (fun c _ => hf_isAdv c = true)
    (fun c s t hs hb hc => step c s t hs hb hc) (fun c t hb r hr => badT_stays c t hb r hr)
    (passesL sL v M dig φ listed chks)
    (hf_allWF_of_inv hf_isAdv (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun c _ hc _ => hc) _
      (hf_passes_adv ..) trivial) (Or.inl h)
  rw [lawWith_via]
  refine coupled_support c fun y hy y' hy' hh => ?_
  rcases hh with ⟨e1, e2⟩ | hb
  · obtain ⟨a1, -, a3⟩ := hf_passes_ans sL v M dig φ listed chks σA y hy
    exact Or.inl ⟨e1, e2, a1, fun hok => ⟨hf_passes_val _ sL v M dig φ listed chks σA y hy hok, a3 hok⟩⟩
  · exact Or.inr hb

theorem hf_coupled_of_support {α β : Type} {Rel : α → β → Prop} (p : PMF α) (p' : PMF β)
    (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b) : Coupled Rel 1 0 p p' := by
  intro F F' _ hF
  simp only [one_mul, add_zero]
  exact mean_le_mean_of_forall _ _ fun a ha b hb => hF a b (h a ha b hb)

theorem hf_bind {α β α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β}
    {f : α → PMF α'} {f' : β → PMF β'} (c : Coupled Rel 1 0 p p')
    (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 0 (p.bind f) (p'.bind f') := by
  simpa using Coupled.bind c c₂

/-- A bad named state stays bad through any run. -/
theorem hf_bad_run {β : Type} (p : ON St β) (τ : NB St × Lin.LState St.F (Free St) ℕ) (h : BadT τ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, BadT r.2 := by
  intro r hr
  rcases h with h | ⟨v, hv⟩
  · exact Or.inl (coll_mono _ τ h r hr)
  · exact Or.inr ⟨v, lt_of_lt_of_le hv (hits_mono _ τ r hr v)⟩

/-- The tail's calls are well formed when the table holds its digest. -/
theorem hf_tail_allWF (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (tab : Dig) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) (σA : SA St) (hview : St.view M = v)
    (hd : σA.1 (.g (.digest (List.ofFn tab ++ M))) = some dig) (hψ : σA.2.1 v ≠ none) :
    AllWF (hostA St) WFC (hf_tail a s i v M φ P k w1 ny ng ncoins dig) σA := by
  refine hf_allWF_of_inv (hf_ok v dig)
    (fun s' : SA St => s'.1 (.g (.digest (List.ofFn tab ++ M))) = some dig ∧ s'.2 = σA.2)
    (fun c s' hc hs r' hr' => ?_) (fun c s' hc hs => ?_) _ ?_ ⟨hd, rfl⟩
  · have hnd : c.isDeal = false := by cases c <;> simp_all [hf_ok, LC.isDeal]
    obtain ⟨h1, h2⟩ := hf_hostA_keeps c hnd s' r' hr'
    exact ⟨h2 _ _ hs.1, h1.trans hs.2⟩
  · obtain ⟨s1, s2⟩ := s'
    obtain ⟨hs1, hs2⟩ := hs
    simp only at hs1 hs2
    subst hs2
    cases c with
    | pt z => cases z with
      | h x => trivial
      | g w => exact hf_lockB_false (by simpa [hf_ok] using hc)
    | named v' α' lab dig' i' =>
      simp only [hf_ok, decide_eq_true_eq] at hc
      obtain ⟨rfl, rfl, rfl, hs⟩ := hc
      refine ⟨⟨List.ofFn tab ++ M, hs1, ?_⟩, (fun h => by rw [hs] at h; cases h), (fun _ => rfl), hψ⟩
      rw [List.drop_left' (List.length_ofFn)]; exact hview
    | _ => trivial
  · simp only [hf_tail, digest, challengeOf, lH, lG]
    repeat (first
      | exact hz_pure _ | exact hz_sample _
      | exact hz_call (by simp [hf_ok, hf_lockB, LLab.second])
      | refine hz_bind ?_ fun _ => ?_ | refine hz_each fun _ => ?_ | refine hz_map ?_
      | refine hz_ite ?_ ?_ | split)

/-- The tail's calls: `H`, the salt, named calls of kinds other than the check, and the row. -/
def hf_tailOk : LC St → Bool
  | .pt (.h _) => true | .pt (.g (.salt ..)) => true | .named _ _ .check _ _ => false | .named .. => true
  | .rowVal .. => true | _ => false

/-- The game's table keeps its checks and multipliers through calls of the tail's kinds. -/
theorem hf_tail_keeps {β : Type} (p : OL St β) (hp : p.Calls (fun c => !hf_tailOk c) 0) (σA : SA St) :
    ∀ r ∈ (lawWith (hostA St) p σA).support, (∀ dig j e, r.2.1 (.g (.check dig j e)) = σA.1 (.g (.check dig j e))) ∧
      ∀ d, r.2.1 (.g (.mult d)) = σA.1 (.g (.mult d)) := by
  refine lawWith_inv_ok hf_tailOk (fun s : SA St => (∀ dig j e, s.1 (.g (.check dig j e)) = σA.1 (.g (.check dig j e))) ∧
      ∀ d, s.1 (.g (.mult d)) = σA.1 (.g (.mult d))) (fun c s hc hs r hr => ?_) p hp ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  obtain ⟨T, ψs, φs⟩ := s
  have hnd : c.isDeal = false := by cases c <;> simp_all [hf_tailOk, LC.isDeal]
  rw [hostA_eq c hnd, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  -- the one point that the call may set
  have key : ∀ z : Point St, (∀ dig j e, z ≠ .g (.check dig j e)) → (∀ d, z ≠ .g (.mult d)) →
      ∀ y ∈ (ro Point.law z T).support, (∀ dig j e, y.2 (.g (.check dig j e)) = T (.g (.check dig j e))) ∧
        ∀ d, y.2 (.g (.mult d)) = T (.g (.mult d)) := by
    intro z h1 h2 y hy
    obtain ⟨e, -⟩ := mem_ro Point.law hy
    exact ⟨fun dig j e' => by rw [e, update_of_ne (h1 dig j e').symm], fun d => by rw [e, update_of_ne (h2 d).symm]⟩
  cases c with
  | pt z =>
    simp only [toPtA, lawWith_call] at hy
    obtain ⟨k1, k2⟩ := key z (by cases z with | h x => simp | g w => cases w <;> simp [hf_tailOk] at hc ⊢)
      (by cases z with | h x => simp | g w => cases w <;> simp [hf_tailOk] at hc ⊢) y hy
    exact ⟨fun dig j e => (k1 dig j e).trans (hs.1 dig j e), fun d => (k2 d).trans (hs.2 d)⟩
  | named v α lab dig' i' =>
    cases lab with
    | check => simp [hf_tailOk] at hc
    | tag b j' =>
      simp only [toPtA, lawWith_call] at hy
      obtain ⟨k1, k2⟩ := key (Point.g (GIn.tag dig' b i' j' (elemAt ψs φs v b α (St.x j') i'))) (by simp) (by simp) y hy
      exact ⟨fun dig j e => (k1 dig j e).trans (hs.1 dig j e), fun d => (k2 d).trans (hs.2 d)⟩
    | key =>
      simp only [toPtA, lawWith_call] at hy
      obtain ⟨k1, k2⟩ := key (Point.g (GIn.key dig' i' (elemAt ψs φs v true α 0 i'))) (by simp) (by simp) y hy
      exact ⟨fun dig j e => (k1 dig j e).trans (hs.1 dig j e), fun d => (k2 d).trans (hs.2 d)⟩
    | pad =>
      simp only [toPtA, lawWith_call] at hy
      obtain ⟨k1, k2⟩ := key (Point.g (GIn.pad dig' i' (elemAt ψs φs v true α 0 i'))) (by simp) (by simp) y hy
      exact ⟨fun dig j e => (k1 dig j e).trans (hs.1 dig j e), fun d => (k2 d).trans (hs.2 d)⟩
  | rowVal v b α i' =>
    simp only [toPtA, lawWith_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hs
  | _ => simp [hf_tailOk] at hc

theorem hf_tail_tailOk (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) :
    (hf_tail a s i v M φ P k w1 ny ng ncoins dig).Calls (fun c => !hf_tailOk c) 0 := by
  simp only [hf_tail, digest, challengeOf, lH, lG]
  repeat (first
    | exact hz_pure _ | exact hz_sample _
    | exact hz_call (by simp [hf_tailOk])
    | refine hz_bind ?_ fun _ => ?_ | refine hz_each fun _ => ?_ | refine hz_map ?_
    | refine hz_ite ?_ ?_ | split)

theorem hf_tail_nodeal (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) :
    (hf_tail a s i v M φ P k w1 ny ng ncoins dig).Calls LC.isDeal 0 := by
  simp only [hf_tail, digest, challengeOf, lH, lG]
  repeat (first
    | exact hz_pure _ | exact hz_sample _
    | exact hz_call (by simp [LC.isDeal])
    | refine hz_bind ?_ fun _ => ?_ | refine hz_each fun _ => ?_ | refine hz_map ?_
    | refine hz_ite ?_ ?_ | split)

/-- **The game's side of the tail**: the vote is recorded, the parts stay, the table grows and keeps its checks and
multipliers. -/
theorem hf_tail_game (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) (σA : SA St) :
    ∀ r ∈ (lawWith (hostA St) (hf_tail a s i v M φ P k w1 ny ng ncoins dig) σA).support,
      r.1.1.isSome ∧ r.1.2 = { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) } ∧ r.2.2 = σA.2 ∧
      ExtT σA.1 r.2.1 ∧ (∀ d j e, r.2.1 (.g (.check d j e)) = σA.1 (.g (.check d j e))) ∧
      ∀ d, r.2.1 (.g (.mult d)) = σA.1 (.g (.mult d)) := by
  intro r hr
  obtain ⟨h1, h2⟩ := lawWith_leaves (hf_tail_some a s i v M φ P k w1 ny ng ncoins dig) _ r hr
  obtain ⟨h3, h4⟩ := hf_hostA_run _ (hf_tail_nodeal a s i v M φ P k w1 ny ng ncoins dig) σA r hr
  obtain ⟨h5, h6⟩ := hf_tail_keeps _ (hf_tail_tailOk a s i v M φ P k w1 ny ng ncoins dig) σA r hr
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem hf_pre_noChk (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F) (k : Key St)
    (w1 : Vec 6 (ZMod 16)) (dig : Dig) : (hf_pre a i v M φ k w1 dig).Calls (fun c => !hf_noChkC c) 0 := by
  simp only [hf_pre, digest, challengeOf, lH, lG]
  repeat (first
    | exact hz_pure _
    | exact hz_call (by simp [hf_noChkC])
    | refine hz_bind ?_ fun _ => ?_
    | refine hz_each fun _ => ?_
    | split)

/-- **The named side of the tail**: up to the pad's call, what `hf_Q` says with pad and check names unchanged; the
pad's call; then a read of the vote's row. -/
theorem hf_tail_named (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512)
    (ncoins : St.C → Share St) (dig : Dig) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r' ∈ (lawWith (Lin.both (hostNB St)) ((hf_tail a s i v M φ P k w1 ny ng ncoins dig).via tB) τ).support,
      ∃ τp yq, hf_Q τ τp ∧ (∀ d j, τp.1.TN (.pad, d, j) = τ.1.TN (.pad, d, j)) ∧
        (∀ d j, τp.1.TN (.check, d, j) = τ.1.TN (.check, d, j)) ∧
        yq ∈ (lawWith (Lin.both (hostNB St)) (namedB v 0 .pad dig i) τp).support ∧ r'.2.1 = yq.2.1 ∧
        r'.2.2.vec = yq.2.2.vec ∧ r'.2.2.hits = yq.2.2.hits ∧
        (∀ w, ∀ r ∈ r'.2.2.seen w, r ∈ yq.2.2.seen w ∨ (w = v ∧ r = sndFun (St.x i))) ∧
        (∀ w, ∀ r ∈ yq.2.2.seen w, r ∈ r'.2.2.seen w) := by
  intro r' hr'
  rw [hf_tail_split, via_bind, mem_lawWith_seq] at hr'
  obtain ⟨yp, hyp, hr'⟩ := hr'
  obtain ⟨yq, hyq, e1, e2, e3, e4, e5⟩ := hf_end_run s i v M P k ny ng ncoins dig yp.1 yp.2 r' hr'
  exact ⟨yp.2, yq, hf_run_Q _ (hf_pre_quiet a i v M φ k w1 dig) τ yp hyp,
    hf_noPad_keep _ (hf_pre_noPad a i v M φ k w1 dig) τ yp hyp,
    hf_noChk_keep _ (hf_pre_noChk a i v M φ k w1 dig) τ yp hyp, hyq, e1, e2, e3, e4, e5⟩

/-- **The facts after a passing finalize vote**, from those before its tail. -/
theorem hf_minv_tail (hV : St.Valid) (sL : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (hi : i ∉ St.C)
    {T T' : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τt τ' : NB St × Lin.LState St.F (Free St) ℕ} (I : MInv sL (T, ψs, φs) τt) (hE : ExtT T T')
    (hchk : ∀ d j e, T' (.g (.check d j e)) = T (.g (.check d j e))) (hmul : ∀ d, T' (.g (.mult d)) = T (.g (.mult d)))
    (hTN : ∀ n x, τt.1.TN n = some x → τ'.1.TN n = some x)
    (hTNc : ∀ d j, τ'.1.TN (.check, d, j) = τt.1.TN (.check, d, j))
    (hTNp : ∀ d j a w α, τ'.1.TN (.pad, d, j) = some (a, w, α) → τt.1.TN (.pad, d, j) = some (a, w, α) ∨ (j = i ∧ w = v))
    (hmk : τ'.1.marked = τt.1.marked)
    (hseen : ∀ w, ∀ r ∈ τ'.2.seen w, r ∈ Lin.spanOf (τt.2.seen w) ∨ (w = v ∧ r = sndFun (St.x i)))
    (hgrow : ∀ w, ∀ r ∈ τt.2.seen w, r ∈ τ'.2.seen w)
    (hpad : ∃ dig a, digOf (absS ψs φs sL) T' i v M = some dig ∧ τ'.1.TN (.pad, dig, i) = some (a, v, 0))
    (hfin : ∃ dig, digOf (absS ψs φs sL) T' i v M = some dig ∧ St.D ≤ (notarizers sL v dig).card ∧
      ∀ j M', sL.v3 j v = some M' → M' = M) :
    MInv { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) } (T', ψs, φs) τ' := by
  set sL' : State St := { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) } with hsL'
  have h3 : ∀ j w, sL'.v3 j w = if j = i ∧ w = v then some M else sL.v3 j w := by
    intro j w
    by_cases hj : j = i
    · subst hj; by_cases hw : w = v
      · subst hw; simp [hsL']
      · simp [hsL', hw]
    · simp [hsL', hj]
  have hn : ∀ w d, notarizers sL' w d = notarizers sL w d := fun w d => rfl
  have hspan : ∀ w, Lin.spanOf (τt.2.seen w) ≤ Lin.spanOf (τ'.2.seen w) :=
    fun w => hf_spanOf_mono fun r hr => Submodule.subset_span (hgrow w r hr)
  have hdig : ∀ j w M', digOf (absS ψs φs sL') T' j w M' = digOf (absS ψs φs sL) T' j w M' := fun j w M' => rfl
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  refine ⟨fun w => ?_, fun j w hj => ?_, fun w r hr => ?_, fun w d α hD hm => ?_, fun d φq hd => ?_,
    fun j w M' d c hv => ?_, fun j κ tab ent hte => ?_, fun j w M' d c hv => ?_, fun j w M' hv => ?_,
    fun j w M' hv => ?_, fun j w M' d c α hv hm => ?_, fun d j a w α hp => ?_, fun j w x hx => ?_,
    fun d j c w α hj hN hc e he => ?_, fun d j w α hj hD hm hN => ?_, fun d j e hd => ?_⟩
  · exact I.locks w
  · rw [h3]; have := I.honest j w hj; refine ⟨this.1, ?_⟩
    split_ifs with h
    · exact absurd (h.1 ▸ hj) hi
    · exact this.2
  · rcases hseen w r hr with h | ⟨rfl, rfl⟩
    · refine (Submodule.span_mono (hf_seen_mono hE w) ?_)
      refine (Submodule.span_le.2 fun r' hr' => ?_) h
      refine Submodule.span_mono (fun x hx => ?_) (I.reads w r' hr')
      rcases hx with (⟨j, M', d, c, α, hj, hv, hm, rfl⟩ | ⟨d, α, hD, hm, rfl⟩) | ⟨j, M', hj, hv, rfl⟩
      · exact Or.inl (Or.inl ⟨j, M', d, c, α, hj, hv, hm, rfl⟩)
      · exact Or.inl (Or.inr ⟨d, α, hD, hm, rfl⟩)
      · by_cases h : j = i ∧ w = v
        · exact Or.inr ⟨j, M, hj, by rw [h3, if_pos h], rfl⟩
        · exact Or.inr ⟨j, M', hj, by rw [h3, if_neg h]; exact hv, rfl⟩
    · exact Submodule.subset_span (Or.inr ⟨i, M, hi, by rw [h3]; simp, rfl⟩)
  · have hm' : T (.g (.mult d)) = some α := by rw [← hmul]; exact hm
    exact hspan w (I.keys w d α hD hm')
  · rw [hmk] at hd; exact I.marked d φq hd
  · obtain ⟨hview, hm, tab, ent, htab, hd⟩ := I.v1dig j w M' d c hv
    refine ⟨hview, ?_, tab, ent, htab, hE _ _ hd⟩
    show (T' (.g (.mult d))).isSome = true
    rw [hmul]; exact hm
  · obtain ⟨ex, ents, he, hT⟩ := I.tabs j κ tab ent hte
    exact ⟨ex, ents, he, hE _ _ hT⟩
  · obtain ⟨α, hα⟩ := I.checks j w M' d c hv
    exact ⟨α, hTN _ _ hα⟩
  · rw [h3] at hv
    split_ifs at hv with h
    · obtain ⟨rfl, rfl⟩ := h; cases hv
      exact hpad
    · obtain ⟨d, b, hd, hp⟩ := I.pads j w M' hv
      exact ⟨d, b, digOf_mono rfl hE hd, hTN _ _ hp⟩
  · rw [h3] at hv
    split_ifs at hv with h
    · obtain ⟨rfl, rfl⟩ := h; cases hv
      obtain ⟨d, hd, hD, hall⟩ := hfin
      refine ⟨d, hd, hD, fun j' M'' hj' => ?_⟩
      rw [h3] at hj'
      split_ifs at hj' with h'
      · cases hj'; rfl
      · exact hall j' M'' hj'
    · obtain ⟨d, hd, hD, hall⟩ := I.fin j w M' hv
      refine ⟨d, digOf_mono rfl hE hd, hD, fun j' M'' hj' => ?_⟩
      rw [h3] at hj'
      split_ifs at hj' with h'
      · obtain ⟨rfl, rfl⟩ := h'; cases hj'
        obtain ⟨-, -, -, hall'⟩ := hfin
        exact (hall' j M' hv).symm
      · exact hall j' M'' hj'
  · have hm' : T (.g (.mult d)) = some α := by rw [← hmul]; exact hm
    exact hgrow w _ (I.rows j w M' d c α hv hm')
  · rw [h3]
    rcases hTNp d j a w α hp with h | ⟨rfl, rfl⟩
    · have := I.padNames d j a w α h
      split_ifs <;> simp_all
    · simp
  · exact I.v1locks j w x hx
  · rw [hTNc] at hN
    have hc' : fstFun α 0 ∉ Lin.spanOf (τt.2.seen w) ∨ St.D ≤ (notarizers sL w d).card := by
      rcases hc with h | h
      · exact Or.inl fun h' => h (hspan w h')
      · exact Or.inr h
    show T' (.g (.check d j e)) ≠ some c
    rw [hchk]; exact I.chkSep d j c w α hj hN hc' e he
  · have hm' : T (.g (.mult d)) = some α := by rw [← hmul]; exact hm
    rw [hTNc] at hN
    show T' (.g (.check d j (elemN ψs φs (.check, d, j) w α))) = none
    rw [hchk]; exact I.chkFull d j w α hj hD hm' hN
  · rw [hmk] at hd; exact I.chkMarked d j e hd

/-! ## The game's flag stays down -/

theorem hf_append_inj {tab tab' : Dig} {M M' : Bytes} (h : List.ofFn tab ++ M = List.ofFn tab' ++ M') :
    tab = tab' ∧ M = M' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨List.ofFn_injective h1, h2⟩

/-- Under no collision, the game's table gives distinct blocks distinct digests. -/
theorem hf_dig_inj {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ : NB St × Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) τ) (hnc : ¬ τ.1.coll) {b b' : Bytes} {d : Dig}
    (h1 : T (.g (.digest b)) = some d) (h2 : T (.g (.digest b')) = some d) : b = b' :=
  (hR.apart hnc).1 b b' d (relC_plain hR (w := .digest b) (by simp [LockPt]) h1)
    (relC_plain hR (w := .digest b') (by simp [LockPt]) h2)

/-- Under no collision, the game's table gives distinct inputs distinct table digests. -/
theorem hf_tab_inj {T : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ : NB St × Lin.LState St.F (Free St) ℕ} (hR : RelC (T, ψs, φs) τ) (hnc : ¬ τ.1.coll) {ex ex' : Bytes}
    {es es' : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {d : Dig}
    (h1 : T (.g (.table ex es)) = some d) (h2 : T (.g (.table ex' es')) = some d) : (ex, es) = (ex', es') :=
  (hR.apart hnc).2.2 ex es ex' es' d (relC_plain hR (w := .table ex es) (by simp [LockPt]) h1)
    (relC_plain hR (w := .table ex' es') (by simp [LockPt]) h2)

/-- **No other honest notarize vote in the view gives the digest to another block or table.** -/
theorem hf_noF3a {sL : State St} {T0 T' : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ0 τ : NB St × Lin.LState St.F (Free St) ℕ} (I0 : MInv sL (T0, ψs, φs) τ0) (hE : ExtT T0 T')
    (hR : RelC (T', ψs, φs) τ) (hnc : ¬ τ.1.coll) {i : Fin St.N} {v : ℕ} {M : Bytes} {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (ht : sL.tabs i (v / St.L) = some (tab, ent))
    {dig : Dig} (hdig : T' (.g (.digest (List.ofFn tab ++ M))) = some dig) :
    ¬ ∃ j M' dig0 c, j ∉ St.C ∧ sL.v1 j v = some (M', dig0, c) ∧ digOf (absS ψs φs sL) T' i v M = some dig0 ∧
      (M' ≠ M ∨ sL.tabs j (v / St.L) ≠ sL.tabs i (v / St.L)) := by
  rintro ⟨j, M', dig0, c, hj, hv, hd, hne⟩
  simp only [digOf, absS, ht] at hd
  rw [hdig] at hd; cases hd
  obtain ⟨hview, -, tab', ent', htab', hdig'⟩ := I0.v1dig j v M' dig c hv
  obtain ⟨e1, e2⟩ := hf_append_inj (hf_dig_inj hR hnc (hE _ _ hdig') hdig)
  subst e1; subst e2
  obtain ⟨ex, es, he, hT⟩ := I0.tabs j _ tab' ent' htab'
  obtain ⟨ex', es', he', hT'⟩ := I0.tabs i _ tab' ent ht
  have := hf_tab_inj hR hnc (hE _ _ hT) (hE _ _ hT')
  simp only [Prod.mk.injEq] at this
  obtain ⟨-, rfl⟩ := this
  rcases hne with h | h
  · exact h rfl
  · rw [htab', ht, ← he, he'] at h; exact h rfl

/-- **The vote's pad point is no pending pad of another vote.** -/
theorem hf_noF2pp {sL : State St} {T0 T' : PTab St} {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)}
    {τ0 τ : NB St × Lin.LState St.F (Free St) ℕ} (I0 : MInv sL (T0, ψs, φs) τ0) (hE : ExtT T0 T')
    (hR : RelC (T', ψs, φs) τ) (hnc : ¬ τ.1.coll) {i : Fin St.N} {v : ℕ} {M : Bytes} {tab : Dig}
    {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (ht : sL.tabs i (v / St.L) = some (tab, ent))
    (hview : St.view M = v) (h30 : sL.v3 i v = none) {dig : Dig}
    (hdig : T' (.g (.digest (List.ofFn tab ++ M))) = some dig) (hD1 : 0 < St.D) (z : GIn St)
    (hz : ∃ e, z = .pad dig i e) : ¬ Pending (absS ψs φs sL) T0 z := by
  rintro ⟨j, w, M', hj, hv, -, hp⟩
  obtain ⟨e, rfl⟩ := hz
  simp only [absS_v3] at hv
  simp only [padPoint, absS_v3, hv] at hp
  split at hp
  · rename_i M'' P0 hMM hPw
    cases hMM
    simp only [Option.map_eq_some_iff] at hp
    obtain ⟨d', hd', he⟩ := hp
    simp only [GIn.pad.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    have hw : w ≠ v := fun e => by rw [e, h30] at hv; cases hv
    obtain ⟨d'', hd'', hD, -⟩ := I0.fin j w M' hv
    simp only at hd''
    rw [hd'] at hd''; cases hd''
    obtain ⟨p, hp⟩ : ∃ p, p ∈ notarizers sL w d' := card_pos.1 (lt_of_lt_of_le hD1 hD)
    simp only [notarizers, mem_filter, mem_univ, true_and] at hp
    obtain ⟨-, Mp, c, hvp⟩ := hp
    obtain ⟨hviewp, -, tabp, entp, htabp, hdigp⟩ := I0.v1dig p w Mp d' c hvp
    obtain ⟨-, e2⟩ := hf_append_inj (hf_dig_inj hR hnc (hE _ _ hdigp) hdig)
    subst e2
    exact hw (hviewp.symm.trans hview)
  · simp at hp

/-- **Every honest finalize vote of the view is on the vote's block**: its digest is full, so it is the vote's digest,
and under no collision one digest has one block. -/
theorem hf_fin_M (hV : St.Valid) {sL : State St} {T0 T' : PTab St} {ψs : ℕ → Option (Known St)}
    {φs : ℕ → Option (Free St)} {τ0 τ : NB St × Lin.LState St.F (Free St) ℕ} (I0 : MInv sL (T0, ψs, φs) τ0)
    (hE : ExtT T0 T') (hR : RelC (T', ψs, φs) τ) (hnc : ¬ τ.1.coll) {v : ℕ} {M : Bytes} {tab : Dig} {dig : Dig}
    (hdig : T' (.g (.digest (List.ofFn tab ++ M))) = some dig) (hfull : St.D ≤ (notarizers sL v dig).card) :
    ∀ j M', sL.v3 j v = some M' → M' = M := by
  intro j M' hv
  obtain ⟨d', hd', hD', -⟩ := I0.fin j v M' hv
  have hn : ∀ d, ∀ p ∈ notarizers sL v d, p ∉ St.C := fun d p hp => by
    simp only [notarizers, mem_filter, mem_univ, true_and] at hp; exact hp.1
  obtain ⟨p, hp⟩ := hf_meet hV (hn dig) (hn d') hfull hD'
  simp only [mem_inter, notarizers, mem_filter, mem_univ, true_and] at hp
  obtain ⟨⟨-, M1, c1, h1⟩, ⟨-, M2, c2, h2⟩⟩ := hp
  rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl, -⟩ := h2
  simp only [digOf, absS] at hd'
  split at hd'
  · rename_i tab' ent' ht'
    exact (hf_append_inj (hf_dig_inj hR hnc (hE _ _ hd') hdig)).2
  · cases hd'

/-- At least `D` of the listed parties are honest. -/
theorem hf_listed_honest (hV : St.Valid) {listed : Finset (Fin St.N)} (hc : listed.card = St.T) :
    St.D ≤ (listed.filter fun j => j ∉ St.C).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := listed) (fun j => j ∈ St.C)
  have h2 : (listed.filter fun j => j ∈ St.C).card ≤ St.C.card := card_le_card fun j hj => (mem_filter.1 hj).2
  rw [hV.2.1] at h2
  simp only [Setting.D, Setting.T] at hc ⊢
  omega

/-- **A pad point already in the table before a vote in a view not opened makes the named run bad.** -/
theorem hf_noF2p (hV : St.Valid) {sL : State St} {T0 T' : PTab St} {ψs : ℕ → Option (Known St)}
    {φs : ℕ → Option (Free St)} {τ0 τp τ : NB St × Lin.LState St.F (Free St) ℕ} (I0 : MInv sL (T0, ψs, φs) τ0)
    (R0 : RelC (T0, ψs, φs) τ0) (hE : ExtT T0 T') (hR : RelC (T', ψs, φs) τ) (hb : ¬ BadT τ) {i : Fin St.N} {v : ℕ}
    {M : Bytes} {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} {P : Fin 4 → St.F → St.F → St.F}
    (hP : sL.locks v = some P) (ht : sL.tabs i (v / St.L) = some (tab, ent)) (hi : i ∉ St.C) (hview : St.view M = v)
    (h30 : sL.v3 i v = none) {dig : Dig} (hdig : T' (.g (.digest (List.ofFn tab ++ M))) = some dig)
    (hfull : St.D ≤ (notarizers sL v dig).card) (hQ : hf_Q τ0 τp)
    (hpadp : ∀ d j, τp.1.TN (.pad, d, j) = τ0.1.TN (.pad, d, j)) {yq : (LLab.pad : LLab St).Ans × (NB St × Lin.LState St.F (Free St) ℕ)}
    (hyq : yq ∈ (lawWith (Lin.both (hostNB St)) (namedB v 0 .pad dig i) τp).support)
    (hhits : τ.2.hits = yq.2.2.hits) :
    ¬ (¬ Opened (absS ψs φs sL) v M ∧ ∃ z, padPoint (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) })
      T' i v = some z ∧ T0 (.g z) ≠ none) := by
  rintro ⟨hno, z, hz, hT0⟩
  have hnc : ¬ τ.1.coll := fun h => hb (Or.inl h)
  rcases I0.locks v with ⟨h1, -, -⟩ | ⟨ψ, φv, h1, h2, h3⟩
  · rw [hP] at h1; cases h1
  rw [hP] at h1; cases h1
  simp only at h2 h3
  have hz' : z = .pad dig i (fullP ψ φv 3 0 (St.x i)) := by
    have hv3 : (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }).v3 i v = some M := by
      simp [absS]
    have hlk : (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }).locks v =
        some (fullP ψ φv) := by simp [absS, fullLocks, h2, h3]
    have hdg : digOf (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }) T' i v M =
        some dig := by simp [digOf, absS, ht, hdig]
    simp only [padPoint, hv3, hlk, hdg, Option.map_some, Option.some.injEq] at hz
    exact hz.symm
  subst hz'
  -- the pad's name is new
  have hTN0 : τ0.1.TN (.pad, dig, i) = none := by
    rcases hn : τ0.1.TN (.pad, dig, i) with _ | ⟨a, w, α⟩
    · rfl
    · exfalso
      have hpn := I0.padNames dig i a w α hn
      obtain ⟨⟨b', hb', hw⟩, -, -, -⟩ := R0.wf _ a w α hn
      have := hf_dig_inj hR hnc (hE _ _ hb') hdig
      subst this
      rw [List.drop_left' List.length_ofFn] at hw
      rw [hview] at hw; subst hw
      exact hpn h30
  -- the pad point is in the named table
  have hTp : τp.1.T (.g (.pad dig i (elemOf ψ φv true 0 0 i))) ≠ none := by
    obtain ⟨b, hb0⟩ := Option.ne_none_iff_exists'.1 hT0
    rcases R0.rest _ b hb0 with h | ⟨n, a, w, α, hn, e⟩
    · show τp.1.T (.g (.pad dig i (fullP ψ φv 3 0 (St.x i)))) ≠ none
      rw [hQ.1 _ _ h]; simp
    · exfalso
      simp only [truePt, Point.g.injEq] at e
      obtain ⟨l, d, j⟩ := n
      cases l <;> simp only [LLab.point, GIn.pad.injEq, reduceCtorEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      rw [hTN0] at hn; cases hn
  -- the second lock's key is not in the span of the reads
  have hdet : sndFun 0 ∉ Lin.spanOf (τp.2.seen v) := by
    intro hin
    have h1 : sndFun 0 ∈ Submodule.span St.F (Seen sL T0 v) := by
      refine (Submodule.span_le.2 fun r hr => ?_) hin
      exact (Submodule.span_le.2 fun r' hr' => I0.reads v r' hr') (hQ.2.2.2.2.2.1 v r hr)
    let S : Set (Module.Dual St.F (Free St)) :=
      {r | ∃ i M dig c α, i ∉ St.C ∧ sL.v1 i v = some (M, dig, c) ∧ T0 (.g (.mult dig)) = some α ∧
        r = fstFun α (St.x i)} ∪
      {r | ∃ dig α, St.D ≤ (notarizers sL v dig).card ∧ T0 (.g (.mult dig)) = some α ∧ r = fstFun α 0}
    have hS : ∀ r ∈ S, ∃ α a, r = fstFun α a := by
      rintro r (⟨_, _, _, _, α, -, -, -, rfl⟩ | ⟨_, α, -, -, rfl⟩)
      · exact ⟨α, _, rfl⟩
      · exact ⟨α, 0, rfl⟩
    have hJ : (finalizers sL v M).card < St.N - 2 * St.f := by
      have h := hno
      simp only [Opened] at h
      exact lt_of_not_ge h
    refine snd_key_hidden hV S hS (finalizers sL v M) hJ (Submodule.span_mono (fun r hr => ?_) h1)
    rcases hr with (h | h) | ⟨j, M', hj, hv, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨j, ?_, rfl⟩
      have := hf_fin_M hV I0 hE hR hnc hdig hfull j M' hv
      subst this
      simp [finalizers, hj, hv]
  have hzc : zcOf (St := St) .pad i ≠ 0 := by
    simp only [zcOf, LLab.at, ptOf]
    exact mul_ne_zero (Zc_zero_ne hV) (hf_Zc_ne hV hi)
  have hψp : τp.1.ψs v = some ψ := by rw [hQ.2.2.2.1, R0.known]; exact h2
  have hvp : τp.2.vec v = some φv := by rw [hQ.2.2.2.2.1, R0.free]; exact h3
  have hpos := hf_pad_hit v dig i ψ φv τp (by rw [hpadp]; exact hTN0) hψp hvp hzc hdet hTp yq hyq
  exact hb (Or.inr ⟨v, by rw [hhits]; exact hpos⟩)

/-- **A passing notarization's polynomial is the digest's key**: each honest listed party's check is at the key's
value, since no other check point of its digest holds its check name's value (`MInv.chkSep`), and `D ≥ f + 1` of them fix
the polynomial (`certifiedSalt_core`, `keyPoly_eval`). -/
theorem hf_noF3c (hV : St.Valid) {sL : State St} {Tt T' : PTab St} {ψs : ℕ → Option (Known St)}
    {φs : ℕ → Option (Free St)} {τt : NB St × Lin.LState St.F (Free St) ℕ} (It : MInv sL (Tt, ψs, φs) τt)
    (Rt : RelC (Tt, ψs, φs) τt) (hmul : ∀ d, T' (.g (.mult d)) = Tt (.g (.mult d))) {i : Fin St.N} {v : ℕ}
    {M : Bytes} {φ : Fin (St.f + 1) → St.F} {listed : Finset (Fin St.N)} {chks : Fin St.N → Fin 32 → Fin 256}
    {P : Fin 4 → St.F → St.F → St.F} (hP : sL.locks v = some P) {dig : Dig}
    (hpass : (listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → sL.v1 j v = some (M, dig, chks j)) ∧
      ∀ j ∈ listed, Tt (.g (.check dig j (Locks.evalRow φ (St.x j)))) = some (chks j))
    (hfull : St.D ≤ (notarizers sL v dig).card)
    (hdig : digOf (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }) T' i v M = some dig) :
    ¬ ∃ dig0 z, digOf (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }) T' i v M = some dig0 ∧
      saltPoint (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }) T' v dig0 = some z ∧
      z ≠ .salt dig0 φ := by
  rintro ⟨dig0, z, hd0, hs, hne⟩
  rw [hdig] at hd0; cases hd0
  rcases It.locks v with ⟨h1, -, -⟩ | ⟨ψ, φv, h1, h2, h3⟩
  · rw [hP] at h1; cases h1
  simp only at h2 h3
  have hlk : (absS ψs φs { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }).locks v = some (fullP ψ φv) := by
    simp [absS, fullLocks, h2, h3]
  rcases hα : T' (.g (.mult dig)) with _ | α
  · simp [saltPoint, hlk, hα] at hs
  · simp only [saltPoint, hlk, hα, Option.some.injEq] at hs
    subst hs
    apply hne
    congr 1
    have hαt : Tt (.g (.mult dig)) = some α := by rw [← hmul]; exact hα
    refine (Locks.certifiedSalt_core (St.x) St.f St.C listed hV.2.2.1 (by simpa using hV.1)
      (le_trans (card_le_card inter_subset_right) (le_of_eq hV.2.1)) (by simpa [Setting.T] using hpass.1.1) _ _
      fun j hj hjC => ?_).symm
    rw [keyPoly_eval hV ψ φv α (St.x j)]
    obtain ⟨α', hN⟩ := It.checks j v M dig (chks j) (hpass.1.2 j hj hjC)
    obtain ⟨-, hm', -, -⟩ := Rt.wf _ _ _ _ hN
    have e : α' = α := by
      have := hm' rfl; simp only at this; rw [hαt] at this; exact (Option.some.inj this).symm
    subst e
    by_contra hneq
    exact It.chkSep dig j (chks j) v α' hjC hN (Or.inr hfull) _ (by
      simp only [elemN, elemAt, h2, h3, elemOf, LLab.second, LLab.at, ptOf, Bool.false_eq_true, if_false]
      exact hneq) (hpass.2 j hj)

/-- A named call changes no other name. -/
theorem hf_named_other (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ y ∈ (lawWith (Lin.both (hostNB St)) (namedB v α lab dig i) τ).support, ∀ n, n ≠ (lab, dig, i) →
      y.2.1.TN n = τ.1.TN n := by
  intro y hy n hn
  unfold namedB at hy
  rw [lawWith_seq, both_inl] at hy
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hy
  have mk : ∀ (c : Option lab.Ans) (t' : NB St × Lin.LState St.F (Free St) ℕ),
      ∀ y ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName (lab, dig, i) v α c)) : ON St _) t').support,
        y.2.1.TN n = t'.1.TN n := by
    intro c t' y hy
    rw [both_inl] at hy
    simp only [hostNB, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    split at hz
    · simp at hz; rw [hz]
    · split at hz
      · simp at hz; rw [hz]; simp [update_of_ne hn]
      · simp only [PMF.mem_support_map_iff] at hz; obtain ⟨a, -, rfl⟩ := hz; simp [update_of_ne hn]
  split at hy
  · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
  · split_ifs at hy with hz
    · exact mk _ τ y hy
    · rw [lawWith_seq, hf_span_Q, PMF.pure_bind] at hy
      split_ifs at hy with hdet
      · rw [lawWith_seq, PMF.mem_support_bind_iff] at hy
        obtain ⟨y', hy', hy⟩ := hy
        rw [mk _ _ y hy]
        rw [both_inr] at hy'
        simp only [Lin.lockHost, PMF.mem_support_map_iff] at hy'
        obtain ⟨z, -, rfl⟩ := hy'; rfl
      · rw [lawWith_seq, PMF.mem_support_bind_iff] at hy
        obtain ⟨y', hy', hy⟩ := hy
        rw [mk _ _ y hy]
        obtain ⟨h1, -⟩ := guesses_run v _ _ τ.1 _ τ.2 y' hy'
        rw [h1]

/-- **The tail of a finalize vote whose checks pass**, from related states before it. -/
theorem hf_stage_tail (hV : St.Valid) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (sL : State St)
    (P : Fin 4 → St.F → St.F → St.F) (k : Key St) (tab : Dig) (ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16)))
    (w1 : Vec 6 (ZMod 16)) (ny : Pair) (ng : ZMod 512) (ncoins : St.C → Share St)
    (hP : sL.locks v = some P) (ht : sL.tabs i (v / St.L) = some (tab, ent)) (hi : i ∉ St.C) (hview : St.view M = v)
    (h30 : sL.v3 i v = none) (σ0 : SA St) (τ0 : NB St × Lin.LState St.F (Free St) ℕ) (hR0 : RelC σ0 τ0)
    (hI0 : MInv sL σ0 τ0) (fl : Prop) (hfl : ¬ fl) (dig : Dig) (σt : SA St)
    (τt : NB St × Lin.LState St.F (Free St) ℕ) (hRt : hf_R sL σ0 τ0 σt τt) (_hBt : ¬ BadT τt)
    (hdig : σt.1 (.g (.digest (List.ofFn tab ++ M))) = some dig)
    (hpass : (listed.card = St.T ∧ ∀ j ∈ listed, j ∉ St.C → sL.v1 j v = some (M, dig, chks j)) ∧
      ∀ j ∈ listed, σt.1 (.g (.check dig j (Locks.evalRow φ (St.x j)))) = some (chks j)) :
    Coupled (fun r r' => ((r.1.1, r.1.2, r.2, fl ∨ badStep (.finalize i v M φ listed chks) (absS σ0.2.1 σ0.2.2 sL) σ0.1
        (absS r.2.2.1 r.2.2.2 r.1.2) r.2.1).1 = (r'.1.1, r'.1.2, r'.2).1 ∧
        RelM (r.1.1, r.1.2, r.2, fl ∨ badStep (.finalize i v M φ listed chks) (absS σ0.2.1 σ0.2.2 sL) σ0.1
          (absS r.2.2.1 r.2.2.2 r.1.2) r.2.1).2 (r'.1.1, r'.1.2, r'.2).2) ∨ BadN (r'.1.1, r'.1.2, r'.2).2) 1 0
      (lawWith (hostA St) (hf_tail a sL i v M φ P k w1 ny ng ncoins dig) σt)
      (lawWith (Lin.both (hostNB St)) ((hf_tail a sL i v M φ P k w1 ny ng ncoins dig).via tB) τt) := by
  have hD1 : 0 < St.D := by have := hV.1; simp only [Setting.D]; omega
  obtain ⟨T0, ψs, φs⟩ := σ0
  obtain ⟨Tt, ψt, φt⟩ := σt
  obtain ⟨Rt, It, hpart, hE0t, hQ0t, hpad0t⟩ := hRt
  simp only [Prod.mk.injEq] at hpart
  obtain ⟨rfl, rfl⟩ := hpart
  simp only at hdig hpass hE0t
  have hψ : ψt v ≠ none := by
    rcases It.locks v with ⟨h1, -, -⟩ | ⟨ψ, φv, h1, h2, -⟩
    · rw [hP] at h1; cases h1
    · simp only at h2; rw [h2]; simp
  have c := coupledL (hf_tail a sL i v M φ P k w1 ny ng ncoins dig) (Tt, ψt, φt) τt
    (hf_tail_allWF a sL i v M φ P k tab w1 ny ng ncoins dig (Tt, ψt, φt) hview hdig hψ) (Or.inl Rt)
  refine coupled_support c fun r hr r' hr' hh => ?_
  rcases hh with ⟨e1, e2⟩ | hbad
  swap
  · exact Or.inr hbad
  by_cases hb : BadT r'.2
  · exact Or.inr hb
  have hnc : ¬ r'.2.1.coll := fun h => hb (Or.inl h)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf_tail_game a sL i v M φ P k w1 ny ng ncoins dig (Tt, ψt, φt) r hr
  obtain ⟨τp, yq, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hf_tail_named a sL i v M φ P k w1 ny ng ncoins dig τt r' hr'
  obtain ⟨n1, n2⟩ := hf_namedB_Q v 0 .pad dig i τp yq q4
  have hr2 : r.2 = (r.2.1, ψt, φt) := Prod.ext rfl g3
  rw [hr2] at e2
  have hET : ExtT T0 r.2.1 := fun z b h => g4 z b (hE0t z b h)
  have hdigE : r.2.1 (.g (.digest (List.ofFn tab ++ M))) = some dig := g4 _ _ hdig
  have hfull : St.D ≤ (notarizers sL v dig).card := by
    refine (hf_listed_honest hV hpass.1.1).trans (card_le_card fun j hj => ?_)
    simp only [mem_filter] at hj
    simp only [notarizers, mem_filter, mem_univ, true_and]
    exact ⟨hj.2, M, chks j, hpass.1.2 j hj.1 hj.2⟩
  have hdigS : digOf (absS ψt φt { sL with v3 := update sL.v3 i (update (sL.v3 i) v (some M)) }) r.2.1 i v M = some dig := by
    simp [digOf, absS, ht, hdigE]
  refine Or.inl ⟨by simp only; rw [e1], by simp only; rw [e1], fun h => h.elim hfl ?_, by simp only; rw [hr2]; exact e2, ?_⟩
  · -- the game's flag stays down
    rintro ⟨-, -, hflag⟩
    simp only [g2, g3] at hflag
    rcases hflag with hf2 | hf2 | hf3 | hf3
    · exact hf_noF2p hV hI0 hR0 hET e2 hb hP ht hi hview h30 hdigE hfull (hf_Q_trans hQ0t q1)
        (fun d j => (q2 d j).trans (hpad0t d j)) q4 q7 hf2
    · obtain ⟨z, hz, hpend⟩ := hf2
      refine hf_noF2pp hI0 hET e2 hnc ht hview h30 hdigE hD1 z ?_ hpend
      simp only [padPoint] at hz
      split at hz
      · rename_i M' P' hM' hP'
        simp only [absS_v3, update_self] at hM'
        cases hM'
        rw [hdigS] at hz
        simp only [Option.map_some, Option.some.injEq] at hz
        exact ⟨_, hz.symm⟩
      · simp at hz
    · exact hf_noF3a hI0 hET e2 hnc ht hdigE hf3
    · exact hf_noF3c hV It Rt g6 hP hpass hfull hdigS hf3
  · -- the facts after the vote
    rw [g2, hr2]
    have hTNp : ∀ d j a w α, r'.2.1.TN (.pad, d, j) = some (a, w, α) →
        τt.1.TN (.pad, d, j) = some (a, w, α) ∨ (j = i ∧ w = v) := by
      intro d j a w α h
      by_cases hn : ((LLab.pad : LLab St), d, j) = (.pad, dig, i)
      · simp only [Prod.mk.injEq, true_and] at hn
        obtain ⟨rfl, rfl⟩ := hn
        refine Or.inr ⟨rfl, ?_⟩
        obtain ⟨⟨b', hb', hw⟩, -, -, -⟩ := e2.wf _ a w α h
        have := hf_dig_inj e2 hnc hb' hdigE
        subst this
        rw [List.drop_left' List.length_ofFn] at hw
        exact hw.symm.trans hview
      · rw [q5, hf_named_other v 0 .pad dig i τp yq q4 _ hn, q2] at h
        exact Or.inl h
    have hpadE : ∃ dig' a, digOf (absS ψt φt sL) r.2.1 i v M = some dig' ∧ r'.2.1.TN (.pad, dig', i) = some (a, v, 0) := by
      obtain ⟨⟨a, w, α⟩, hx⟩ := Option.isSome_iff_exists.1 n2
      rw [← q5] at hx
      obtain ⟨⟨b', hb', hw⟩, -, hα, -⟩ := e2.wf _ a w α hx
      have := hf_dig_inj e2 hnc hb' hdigE
      subst this
      rw [List.drop_left' List.length_ofFn] at hw
      have hw' : w = v := hw.symm.trans hview
      subst hw'
      have hα0 : α = 0 := hα rfl
      subst hα0
      exact ⟨dig, a, by simp [digOf, absS, ht, hdigE], hx⟩
    refine hf_minv_tail hV sL i v M hi It g4 g5 g6 (fun n x h => ?_) (fun d j => ?_) hTNp ?_ (fun w r hr => ?_)
      (fun w r hr => ?_) hpadE ⟨dig, by simp [digOf, absS, ht, hdigE], hfull, hf_fin_M hV hI0 hET e2 hnc hdigE hfull⟩
    · rw [q5]; exact n1.2.1 n x (q1.2.1 n x h)
    · rw [q5, hf_named_other v 0 .pad dig i τp yq q4 _ (by simp), q3]
    · rw [q5, n1.2.2.1, q1.2.2.1]
    · rcases q8 w r hr with h | h
      · exact Or.inl (hf_spanOf_mono (q1.2.2.2.2.2.1 w) (n1.2.2.2.2.2.1 w r h))
      · exact Or.inr h
    · exact q9 w r (n1.2.2.2.2.2.2.2.2 w r (q1.2.2.2.2.2.2.2.2 w r hr))

/-- The coupling of a finalize vote. -/
theorem moveC_finalize (hV : St.Valid) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (u : LA St) (w : LN St) (hM : RelM u w)
    (hB : ¬ BadN w) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelM r.2 r'.2) ∨ BadN r'.2) 1 0 (hLA St a (.finalize i v M φ listed chks) u)
      (hLN St a (.finalize i v M φ listed chks) w) := by
  obtain ⟨sL, σ0, fl⟩ := u
  obtain ⟨sL', τ0⟩ := w
  obtain ⟨e0, hfl, hR0, hI0⟩ := hM
  simp only at e0 hfl hR0 hI0
  subst e0
  simp only [hLA, hLN]
  refine Coupled.map ?_
  rcases hf_prog a i v M φ listed chks sL with hp | ⟨P, k, tab, ent, n, w1, ny, ng, ncoins, hP, hk, ht, he, hn, hi,
    hview, h30, hp⟩
  · rw [hp]
    simp only [lawWith_pure, via_pure]
    refine coupled_pure_pure (Or.inl ⟨rfl, rfl, fun h => h.elim hfl ?_, hR0, hI0⟩)
    rintro ⟨h0, h1, -⟩
    simp only [absS_v3] at h0 h1; rw [h0] at h1; cases h1
  · rw [hp]
    unfold hf_main
    rw [lawWith_seq, via_bind, lawWith_seq]
    refine hf_bind (hf_stage_digest hV sL _ σ0 τ0 hR0 hI0) fun y y' hy => ?_
    rcases hy with ⟨e1, hR1, hd1⟩ | hb1
    · rw [← e1, lawWith_seq, via_bind, lawWith_seq]
      refine hf_bind (hf_stage_passes hV sL v M y.1 φ listed chks σ0 τ0 y.2 y'.2 hR1) fun z z' hz => ?_
      rcases hz with ⟨e2, hR2, hE2, hpass⟩ | hb2
      · by_cases hbt : BadT z'.2
        · exact hf_coupled_of_support _ _ fun r _ r' hr' => Or.inr (hf_bad_run _ _ hbt r' hr')
        by_cases hok : z.1
        · have hok' : z'.1 := e2 ▸ hok
          rw [if_pos hok, if_pos hok']
          exact hf_stage_tail hV a i v M φ listed chks sL P k tab ent w1 ny ng ncoins hP ht hi hview h30 σ0 τ0 hR0
            hI0 fl hfl y.1 z.2 z'.2 hR2 hbt (hE2 _ _ hd1) (hpass hok)
        · have hok' : ¬ z'.1 := e2 ▸ hok
          rw [if_neg hok, if_neg hok', via_pure]
          simp only [lawWith_pure]
          refine coupled_pure_pure (Or.inl ⟨rfl, rfl, fun h => h.elim hfl ?_, hR2.1, ?_⟩)
          · rintro ⟨h0, h1, -⟩
            simp only [absS_v3] at h0 h1; rw [h0] at h1; cases h1
          · have hz2 : z.2 = (z.2.1, σ0.2.1, σ0.2.2) := Prod.ext rfl hR2.2.2.1
            simpa using hR2.2.1
      · exact hf_coupled_of_support _ _ fun r _ r' hr' => Or.inr (hf_bad_run _ _ hb2 r' hr')
    · exact hf_coupled_of_support _ _ fun r _ r' hr' => Or.inr (hf_bad_run _ _ hb1 r' hr')

end Freshet.Views
