import SeedEngine.Setup.Witness.Designs
import SeedEngine.Setup.Proof.MarksTools
/-! # Controls for pair keys from a KEM

Three holders are honest, and only holder 2 starts a run. A network that learns the pair keys of this run makes the MACs of the
two others, and holder 2 stores alone. It learns them if the KEM hides nothing, or if a pair key hashes one secret alone. -/
noncomputable section
namespace SeedEngine.Setup.Witness.Kem
open Finset Classical Common Common.Hop Setting Proof
open Function hiding eval
open GyreHelped.Links (Key Nil eachOf)
open GyreHelped.Links.Kem (Ask)
open SeedEngine.Keyed (answering)

section General
variable {G : Setting} {W : G.Wiring} (cut : G.Pairing Key → G.Pairing Key)

/-- The code on bytes, where the hash for a pair key reads `cut` of its input. -/
def box (ek : G.H → W.κ.EK) : Box W (G.Call G.K ⊕ Outer W) (Two Call.Ans Outer.Ans) Key G.K :=
  { onBytes ek with link := fun z => .ask (.inr (.inr (cut z))) .ret }

/-- The KEM with fresh coins. -/
def live (keys : G.H → W.κ.EK × W.κ.DK) : (q : Ask W.κ G.H G.Slot) → Prog Empty Nil q.Reply
  | .link x => sample (W.κ.encaps (keys x.host).1)
  | .open j c => pure (W.κ.decaps (keys j).2 c)

/-- The real world with this code. -/
def wiredWith (A : Network W Prop) : ℝ := Env.closed.Pr do
  let keys ← sample (eachOf fun _ : G.H => W.κ.keygen)
  (aside (fun _ => unif G.K) ((·.1.1) <$> (A.serve (layer (box cut fun j => (keys j).1)) fun _ => none).serve underBytes
    fun _ => .unused)).via (live keys)

/-- With the whole input it is the real world of the theorem. -/
theorem wiredWith_id (A : Network W Prop) : wiredWith id A = wired A := by
  unfold wiredWith wired
  congr 3

theorem keeps_mem {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (h : (q : Q) → σ → PMF (R q × σ)) (ν : (z : Z) → PMF (V z))
    (p : Prog (Q ⊕ Z) (Two R V) α) {T s r} (hr : r ∈ (lawWith h (p.serve (keeps ν) T) s).support) :
    Grows T r.1.2 ∧ ∀ g, Fits g r.1.2 → (r.1.1, r.2) ∈ (lawWith h (p.via (answering g)) s).support := by
  induction p generalizing T s with
  | ret a => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl _, fun _ _ => mem_lawWith_pure.2 rfl⟩
  | draw l k ih =>
    obtain ⟨b, hb, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b k).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b k).2 g hg⟩⟩
  | ask c k ih =>
    rcases c with q | z
    · obtain ⟨b, hb, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ⟨(ih b.1 k).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b.1 k).2 g hg⟩⟩
    · cases e : T z with
      | some v =>
        simp only [Prog.serve, keeps, e] at hr
        have := ih v hr
        exact ⟨this.1, fun g hg => by have k := this.2 g hg; rwa [← hg z v (this.1 z v e)] at k⟩
      | none =>
        simp only [Prog.serve, keeps, e] at hr
        obtain ⟨v, -, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        have := ih v (T := update T z (some v)) k
        refine ⟨fun y w d => this.1 y w ?_, fun g hg => by
          have k := this.2 g hg; rwa [← hg z v (this.1 z v (update_self ..))] at k⟩
        rwa [update_of_ne fun c : y = z => by subst c; rw [e] at d; cases d]

/-- `F` under the key of a link. -/
abbrev bytes (W : G.Wiring) : Fn G G.K := fun y => W.F y.1 y.2.label
/-- The honest parties, the KEM and a fixed function for the hash. -/
def flat (keys : G.H → W.κ.EK × W.κ.DK) (g : G.Pairing Key → G.K) :
    (c : G.Call G.K ⊕ Outer W) → G.State G.K → PMF (Two Call.Ans Outer.Ans c × G.State G.K)
  | .inl c, s => answers honest (bytes W) c s
  | .inr (.inl (.link x)), s => (W.κ.encaps (keys x.host).1).map (·, s)
  | .inr (.inl (.open j c)), s => .pure (W.κ.decaps (keys j).2 c, s)
  | .inr (.inr z), s => .pure (g z, s)

/-- An event that comes on all keys and all answers of the hash is sure. -/
theorem sure_wired {A : Network W Prop} (h : ∀ keys, (∀ j, keys j ∈ W.κ.keygen.support) → ∀ g,
    Runs (under (flat keys g) (layer (box cut fun j => (keys j).1))) A (fun _ => none, fun _ => .unused) fun a _ => a) :
    wiredWith cut A = 1 := by
  rw [wiredWith, Env.Pr, Net.apply_true fun a ha => ?_, ENNReal.toReal_one]
  rw [Env.law_sample_seq, PMF.mem_support_bind_iff] at ha
  obtain ⟨keys, hk, ha⟩ := ha
  have good (j) : keys j ∈ W.κ.keygen.support := by
    by_contra n
    have := GyreHelped.Links.mean_eachOf_update (fun _ : G.H => W.κ.keygen) j fun v => ind (v j ∉ W.κ.keygen.support)
    simp only [update_self, mean_const] at this
    exact (mean_ind_eq_zero _ _).1 (this.trans ((mean_ind_eq_zero _ _).2 fun _ k n => n k)) keys hk n
  simp only [Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, lawWith_via, aside, lawWith_map] at ha
  obtain ⟨u, -, _, ⟨r, hr, rfl⟩, rfl⟩ := ha
  obtain ⟨g, hg⟩ := exists_fits r.1.2
  have k := (keeps_mem _ _ _ hr).2 g hg
  rw [via_map, via_serve, mem_lawWith_map] at k
  obtain ⟨x, hx, e⟩ := k
  rw [lawWith_serve, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have ab := lawWith_abs (h := under (fun q t => lawWith Env.closed.answer (live keys q) t)
    fun c s => (underBytes c s).via (answering (Y := fun _ => G.K) g)) Prod.fst (h' := flat keys g) (fun c s => by
      rcases c with c | (x | ⟨j, c⟩) | z
      · simp only [under, underBytes, via_via, PMF.map_comp]
        exact (congrArg (PMF.map _) (Marking.lawWith_answered _ (bytes W) _ _)).trans ((PMF.map_comp ..).trans (PMF.map_id _))
      · simp only [under, underBytes, PMF.map_comp]
        exact (congrArg (PMF.map _) (lawWith_seq ..)).trans (by
          simp only [answering, lawWith_call, live, lawWith_sample, PMF.bind_map, PMF.map_bind, flat, comp_def]
          exact congrArg _ (funext fun _ => PMF.pure_map ..))
      · simp only [under, underBytes, PMF.map_comp]
        exact (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans (PMF.pure_map ..)
      · simp only [under, underBytes, PMF.map_comp]; exact PMF.pure_map ..)
    (A.serve (layer (box cut fun j => (keys j).1)) fun _ => none) (fun _ => .unused, u)
  have m : (y.1, y.2.1) ∈ (lawWith (flat keys g) (A.serve (layer (box cut fun j => (keys j).1)) fun _ => none)
      fun _ => .unused).support := ab ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩
  rw [lawWith_serve, PMF.mem_support_map_iff] at m
  obtain ⟨w, hw, d⟩ := m
  exact (congrArg Prod.fst e).mp ((congrArg (·.1.1) d).mp (h keys good g w hw))

section Runs
variable {Q Q' σ τ α β ι : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)}
theorem runs_under {k : (x : Q') → τ → Prog Q R (R' x × τ)} {x : Q'} {f : R' x → Prog Q' R' α} {t s P}
    (a : Runs h (k x t) s fun r s' => Runs (under h k) (f r.1) (r.2, s') P) : Runs (under h k) (.ask x f) (t, s) P :=
  runs_ask fun r hr => by obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact a y hy
theorem runs_draw {l : PMF β} {k : β → Prog Q R α} {s P} (a : ∀ b ∈ l.support, Runs h (k b) s P) : Runs h (.draw l k) s P :=
  fun r hr => let ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; a b hb r e
theorem runs_eachOf [Fintype ι] {f : ι → Prog Q R β} {E : ι → β → Prop} {s : σ}
    (hf : ∀ i, Runs h (f i) s fun a s' => E i a ∧ s' = s) : Runs h (eachOf f) s fun v s' => (∀ i, E i (v i)) ∧ s' = s := by
  have k {n : ℕ} (e : Fin n → ι) : Runs h (each n fun i => f (e i)) s fun v s' => (∀ i, E (e i) (v i)) ∧ s' = s := by
    induction n with
    | zero => exact runs_pure ⟨fun i => i.elim0, rfl⟩
    | succ n ih =>
      refine runs_bind (hf _) ?_
      rintro a _ ⟨ha, rfl⟩
      refine runs_bind (ih fun i => e i.succ) fun v _ k => runs_pure ⟨fun i => ?_, k.2⟩
      cases i using Fin.cases
      exacts [ha, k.1 _]
  exact runs_bind (k _) fun v _ e => runs_pure ⟨fun i => by simpa using e.1 (Fintype.equivFin ι i), e.2⟩
end Runs
end General

variable {K : Type} [AddCommGroup K] [Fintype K] {W : (small ∅ K).Wiring}

/-- Holder 2 runs alone. The network hands it one ciphertext of its own making for both peers (`pick`), and guesses the secret
that holder 2 sent from its ciphertext (`second`). It hashes both, and makes the MACs under these keys. -/
def forge (pick : (Fin 3 → W.κ.EK) → PMF (W.κ.CT × Key)) (second : (Fin 3 → W.κ.EK) → Fin 3 → Option W.κ.CT → Key) :
    Network W Unit :=
  .ask (.inl .keys) fun ek => .ask (.inl (.start 0 2 ())) fun a => .ask (.inl (.name 0 fun _ => a.getD 0)) fun o =>
  .draw (pick ek) fun c =>
  let x := naming (G := small ∅ K) () fun _ => a.getD 0
  let z (l : Fin 3) : (small ∅ K).Pairing Key := (0, s(2, l), c.2, second ek l (o.bind (·.2 l)))
  .ask (.inl (.hash (z 0))) fun k₀ => .ask (.inl (.hash (z 1))) fun k₁ =>
  .ask (.inl (.deal 0 fun _ => c.1)) fun _ => .ask (.inl (.echo 0 0)) fun _ =>
  let key : K := 0 - @id K (W.F k₀ (Plain.label (x, s(2, 0), .inl (.send () 0 2))))
  .ask (.inl (.finish 0 fun l => W.F (if l = 0 then k₀ else k₁) (Plain.label (x, s(2, l), .inl (.echo l 2 fun _ => key))))) fun _ =>
  pure ()

theorem due {links : Fin 3 → K} {x l k k₀} (e : links l = k) (e₀ : links 0 = k₀) :
    let r := taken (bytes W) (derived (bytes W) ⟨2, x, links, 0⟩) 0
    Proof.get (bytes W) r l (.echo l r.party (r.both l)) = W.F k (Plain.label (x, s(2, l), .inl (.echo l 2 fun _ =>
      0 - @id K (W.F k₀ (Plain.label (x, s(2, 0), .inl (.send () 0 2))))))) := by
  subst e e₀
  intro r
  rw [show r.both l = fun _ => 0 - @id K (W.F (links 0) (Plain.label (x, s(2, 0), .inl (.send () 0 2)))) from funext fun U =>
    (if_pos (by simp [common_small])).trans (if_pos (by simp [Gets, derived]))]
  rfl

theorem forged (cut) {pick second} (hp : ∀ keys : Fin 3 → W.κ.EK × W.κ.DK, (∀ j, keys j ∈ W.κ.keygen.support) →
      ∀ c ∈ (pick fun j => (keys j).1).support, ∀ l, ∀ e ∈ (W.κ.encaps (keys l).1).support, ∀ n a,
      cut (n, a, W.κ.decaps (keys 2).2 c.1, e.2) = (n, a, c.2, second (fun j => (keys j).1) l (some e.1))) :
    wiredWith cut (storesOn (forge (W := W) pick second) 0 ()) = 1 := sure_wired cut fun keys hk g => by
  refine runs_under (runs_pure ?_)
  refine runs_under (runs_ask fun r hr => ?_)
  obtain ⟨a, rfl⟩ := on_start (G := small ∅ K) (g := bytes W) rfl (notMem_empty _) (mem_univ _) r hr
  refine runs_pure ?_
  refine runs_under (runs_sure (on_name (G := small ∅ K) (i := 2) (τ := ()) (by simp)) ?_)
  show Runs _ (eachOf _ >>= _) _ _
  refine runs_bind (runs_eachOf
    (E := fun l (o : Option (W.κ.CT × Key)) => l ≠ 2 → ∃ e ∈ (W.κ.encaps (keys l).1).support, o = some e) fun l => ?_) ?_
  · split_ifs with p q
    · exact absurd q (notMem_empty _)
    · exact runs_ask fun r hr => by
        obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact runs_pure ⟨fun _ => ⟨e, he, rfl⟩, rfl⟩
    · exact runs_pure ⟨fun n => absurd (by simpa using n) p, rfl⟩
  rintro out _ ⟨ho, rfl⟩
  refine runs_pure (runs_draw fun c hc => ?_)
  refine runs_under (runs_sure rfl (runs_pure ?_))
  refine runs_under (runs_sure rfl (runs_pure ?_))
  refine runs_under ?_
  simp only [layer, update_self]
  refine runs_bind (runs_eachOf (E := fun l (k : K) => l ≠ 2 →
    k = g (0, s(2, l), c.2, second (fun j => (keys j).1) l ((out l).map Prod.fst))) fun l => ?_) ?_
  · by_cases n : l = 2
    · cases out l
      exacts [runs_pure ⟨fun k => absurd n k, rfl⟩, runs_sure rfl (runs_sure rfl (runs_pure ⟨fun k => absurd n k, rfl⟩))]
    · obtain ⟨e, he, d⟩ := ho l n
      rw [d]
      refine runs_sure rfl (runs_sure rfl (runs_pure ⟨fun _ => congrArg g ?_, rfl⟩))
      rw [if_neg (by omega)]
      exact hp keys hk c hc l e he _ _
  rintro links _ ⟨hl, rfl⟩
  have up {ρ : (small ∅ K).Run K} {s : (small ∅ K).State K} {m} : @update _ _ (fun _ _ => propDecidable _) s m ρ m = ρ :=
    @update_self _ _ (fun _ _ => propDecidable _) ..
  refine runs_sure (on_deal (G := small ∅ K) (i := 2) up) (runs_pure ?_)
  refine runs_under (runs_sure (on_echo (G := small ∅ K) up) (runs_pure ?_))
  refine runs_under (runs_sure (on_finish (G := small ∅ K) up fun l p => ?_) (runs_pure ?_))
  · have k₀ := hl 0 (show (0 : Fin 3) ≠ 2 by decide)
    rcases cases3 l with rfl | rfl | rfl
    · exact (due k₀ k₀).symm
    · exact (due (hl 1 (show (1 : Fin 3) ≠ 2 by decide)) k₀).symm
    · simp [Live.peers, taken, derived] at p
  exact runs_under (runs_sure (on_result (G := small ∅ K) up) (runs_pure (runs_pure ⟨_, rfl, trivial⟩)))

/-- **In the ideal world holder 2 never stores,** whatever the simulator does, since holder 0 has started no run. -/
theorem never_stores (pick second) (S) : (idealWith Wire.opens S).law (storesOn (forge (W := W) pick second) 0 ()) True = 0 :=
  never_alone (G := small ∅ K) _ _ (j := 0) (mem_univ _) (notMem_empty _) (by simp [forge, Prog.Calls, pure, Wire.opens]) _

/-- The network against the toy scheme, which reads each secret from its ciphertext and the public key. -/
def reader (F : K → (small ∅ K).Known) : Network (toy (small ∅ K) F) Prop :=
  storesOn (forge (W := toy (small ∅ K) F) (fun ek => .pure (ek 2, 0)) fun (ek : Fin 3 → Key) l (c : Option Key) => c.getD 0 - ek l) 0 ()

/-- **The KEM must hide its secrets.** On the toy scheme and under any keyed function, holder 2 surely stores alone. -/
theorem open_kem (F : K → (small ∅ K).Known) : wired (reader F) = 1 := by
  rw [← wiredWith_id]
  refine forged id fun keys hk c hc l e he n a => ?_
  obtain ⟨k, -, e₂⟩ := (PMF.mem_support_map_iff _ _ _).1 (hk 2)
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  cases (PMF.mem_support_pure_iff _ _).1 hc
  simp [← e₂, toy]

/-- So the two worlds lie as far apart as they can, for each simulator. -/
theorem open_kem_apart (F : K → (small ∅ K).Known) (S) : wired (reader F) - (idealWith Wire.opens S).Pr (reader F) = 1 := by
  rw [open_kem, Env.Pr, show (idealWith Wire.opens S).law (reader F) True = 0 from never_stores _ _ S, ENNReal.toReal_zero, sub_zero]

/-- A pair key that hashes the secret of the lesser party alone. -/
def firstOnly (z : (small ∅ K).Pairing Key) : (small ∅ K).Pairing Key := (z.1, z.2.1, z.2.2.1, 0)

variable (W) in
/-- The network that encapsulates to holder 2 itself. -/
def replacer : Network W Prop := storesOn (forge (W := W) (fun ek => W.κ.encaps (ek 2)) fun _ _ _ => 0) 0 ()

/-- **A pair key must hash both secrets.** If it hashes one alone, then on any scheme that never fails and under any keyed function
a network that replaces ciphertexts surely makes holder 2 store alone, which no simulator over the ideal step can show. -/
theorem one_secret (right : ∀ k ∈ W.κ.keygen.support, ∀ c ∈ (W.κ.encaps k.1).support, W.κ.decaps k.2 c.1 = c.2) (S) :
    wiredWith firstOnly (replacer W) - (idealWith Wire.opens S).Pr (replacer W) = 1 := by
  rw [Env.Pr, replacer, never_stores, ENNReal.toReal_zero, sub_zero]
  exact forged _ fun keys hk c hc l e _ n a => by rw [firstOnly, right _ (hk 2) c hc]

end SeedEngine.Setup.Witness.Kem
