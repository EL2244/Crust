import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.ClientTools
import Sylvanite.Proof.Math.Nizk.Natural
/-! Sessions of simulated clients with honest servers under a fixed hash function. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (X : S.ClientSim)
  {M : Model Q R} {α : Type} {H : ∀ q, R q}

/-- A key that KeyGen may return under `H`. -/
def Generated (H : ∀ q, R q) (k : S.SK × Bytes) : Prop :=
  ∃ s ∈ S.seed.support, ∃ l, May H (S.keyGen s) (l, some k)

/-- When a simulated client accepts the honest server's response, it has one deviation per input, and the
function that gives each output is `val`. -/
def OutLaw (e : Bool) (val : S.SK × Bytes → Bytes → Bytes → Option Bytes) (H : ∀ q, R q) : Prop :=
  ∀ k, S.Generated H k → ∀ l ck, May H (S.validate k.2 (some (S.ref k.1))) (l, some ck) →
    ∀ t lens l₁ req st, May H (X.start ck t lens) (l₁, some (req, st)) →
    ∀ l₂ resp, May H (S.blindEval k.1 t req) (l₂, some resp) →
    ∀ l₃ d st', May H (X.finish st resp) ((l₃, some d), st') →
      d.length = lens.length ∧ ∀ a ∈ d, ∀ x, Gives H (X.fn ck (if e then X.one else a) t x) (val k t x)

/-- Derived seeds are seeds. -/
def Derives (H : ∀ q, R q) : Prop := ∀ m l s, May H (S.derive m l) s → s ∈ S.seed.support

theorem fresh_derives : S.fresh.Derives H := fun _ _ _ h => by simpa [May, fresh] using h

/-- A session up to the verdict. It takes only the lengths of the inputs. -/
def blank (k : S.SK × Bytes) (t : Bytes) (lens : List ℕ) :
    Comp Q R (List Leak × Option Bytes × Option Bytes × Bool) := do
  let (l₀, ck) ← S.validate k.2 (some (S.ref k.1))
  let some ck := ck | pure ([l₀], none, none, false)
  let (l₁, o) ← X.start ck t lens
  let some (req, st) := o | pure ([l₀, l₁], none, none, false)
  let (l₂, resp) ← S.blindEval k.1 t req
  let some resp := resp | pure ([l₀, l₁, l₂], some req, none, false)
  let ((l₃, d), _) ← X.finish st resp
  pure ([l₀, l₁, l₂, l₃], some req, some resp, d.isSome)

theorem eval_mapM_zip {A B : Type} {f : Bytes × A → Comp Q R B} {v : Bytes → B} :
    ∀ {xs : List Bytes} {d : List A}, d.length = xs.length →
      (∀ x, ∀ a ∈ d, Gives H (f (x, a)) (v x)) → Gives H ((xs.zip d).mapM f) (xs.map v)
  | [], _, _, _ => by simp [Gives]
  | x :: xs, [], h, _ => by simp at h
  | x :: xs, a :: d, h, hf => by
    have h1 : (f (x, a)).eval H = _ := hf x a (by simp)
    have h2 : ((xs.zip d).mapM f).eval H = _ :=
      eval_mapM_zip (by simpa using h) fun x a ha => hf x a (by simp [ha])
    simp [Gives, h1, h2]

variable {S X} {e : Bool} {val : S.SK × Bytes → Bytes → Bytes → Option Bytes}

theorem eval_session (h : S.OutLaw X e val H) {k} (hk : S.Generated H k) (t xs) :
    ((S.simulated X e).session k.1 k.2 t xs).eval H =
      ((S.blank X k t (xs.map List.length)).eval H).map fun r =>
        (r.1, r.2.1, r.2.2.1, if r.2.2.2 then some (xs.map fun x => (val k t x).getD []) else none) := by
  simp only [session, request, simulated, blank, eval_bind, PMF.map_bind, PMF.bind_bind]
  refine bind_congr_support _ ?_
  rintro ⟨l₀, _ | ck⟩ h0
  · simp [PMF.pure_map]
  simp only [eval_map, PMF.bind_map, eval_bind, PMF.map_bind]
  refine bind_congr_support _ ?_
  rintro ⟨l₁, _ | ⟨req, st⟩⟩ h1
  · simp [PMF.pure_map]
  simp only [Function.comp, Prod.map, id, Option.map, eval_bind, PMF.map_bind]
  refine bind_congr_support _ ?_
  rintro ⟨l₂, _ | resp⟩ h2
  · simp [PMF.pure_map]
  simp only [eval_bind, PMF.map_bind, PMF.bind_bind]
  refine bind_congr_support _ ?_
  rintro ⟨⟨l₃, _ | d⟩, st'⟩ h3
  · simp [PMF.pure_map]
  obtain ⟨a, b⟩ := h k hk _ _ h0 _ _ _ _ _ h1 _ _ h2 _ _ _ h3
  have := eval_mapM_zip (H := H) (xs := xs) (d := d) (v := fun x => (val k t x).getD [])
    (f := fun xd => (·.getD []) <$> X.fn ck (if e then X.one else xd.2) t xd.1) (by simpa using a)
    fun x a ha => by
      have : (X.fn ..).eval H = _ := b a ha x
      simp [Gives, this, PMF.pure_map]
  simp only [Gives] at this
  simp [this, PMF.pure_map]

/-- All keys of the servers come from KeyGen. -/
def AllGenerated {St : Type} (S : Scheme Q R Leak) (H : ∀ q, R q) (s : Final.Servers S.SK St) : Prop :=
  ∀ k, some k ∈ s.keys → S.Generated H k

theorem allGenerated_step (hd : S.Derives H) (q : Srv) (s : S.Servers) (hs : S.AllGenerated H s) :
    ∀ o ∈ ((S.servers q s).eval H).support, S.AllGenerated H o.2 := by
  have on : ∀ {β} i (d : β) c, ∀ o ∈ ((S.onKey s i d c).eval H).support, o.2 = s := by
    intro β i d c o ho
    unfold onKey at ho; split at ho <;> simp at ho
    · obtain ⟨_, -, rfl⟩ := ho; rfl
    · rw [ho]
  intro o ho
  cases q with
  | key src =>
    have seed : ∀ o ∈ ((S.newSeed src s).eval H).support,
        o.2.keys = s.keys ∧ ∀ x, o.1 = some x → x ∈ S.seed.support := by
      intro o ho
      rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed] at ho
      · simp at ho; obtain ⟨x, hx, rfl⟩ := ho; simpa using hx
      · split at ho <;> simp at ho
        · subst ho; simp
        · obtain ⟨m, _, -, x, hx, rfl⟩ := ho
          exact ⟨rfl, fun _ e => Option.some.inj e ▸ hd m l x hx⟩
    simp only [servers, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨_ | x, s'⟩, h1, h2⟩ := ho <;> obtain ⟨a, b⟩ := seed _ h1 <;> simp at h2
    · subst h2; intro k hk; simp at hk; exact hs k (a ▸ hk)
    · obtain ⟨l, k', h2, rfl⟩ := h2
      intro k hk; simp at hk
      rcases hk with hk | rfl
      exacts [hs k (a ▸ hk), ⟨x, b x rfl, l, h2⟩]
  | start i t xs =>
    simp only [servers, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨⟨l, r⟩, s'⟩, h1, h2⟩ := ho
    obtain rfl : s' = s := on _ _ _ _ h1
    simp at h2; subst h2; exact hs
  | finish j r =>
    simp only [servers] at ho; split at ho <;> simp at ho
    · obtain ⟨_, _, _, -, rfl⟩ := ho; exact hs
    · subst ho; exact hs
  | _ => simp only [servers] at ho; exact on _ _ _ o ho ▸ hs

/-- `S.simulated X e`, in a form that shows its types. -/
abbrev simd (S : Scheme Q R Leak) (X : S.ClientSim) (e : Bool) : Scheme Q R Leak :=
  S.reclient ((S.CK × Bytes × List Bytes) × X.St) (S.simulated X false).blind
    (S.simulated X e).finalize

variable {ok : (∀ q, R q) → Prop}

/-- Parties that agree on the states that they reach. -/
theorem serve_congr {G σ : Type} {RG : G → Type} {h h' : ∀ q, σ → Comp Q R (RG q × σ)}
    (hM : M.Pointwise ok) (I : (∀ q, R q) → σ → Prop)
    (hI : ∀ H, ok H → ∀ q s, I H s → ∀ o ∈ ((h q s).eval H).support, I H o.2)
    (e : ∀ H, ok H → ∀ q s, I H s → (h q s).eval H = (h' q s).eval H) (A : M.Adv G RG α) {s : σ}
    (hs : ∀ H, I H s) : M.run (Prod.fst <$> serve h A s) = M.run (Prod.fst <$> serve h' A s) := by
  refine hM.run_eq fun H hH _ x t => ?_
  have step : ∀ q s s', s = s' ∧ I H s → Lift (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2 ∧ I H o.2) 0
      ((h q s).eval H) ((h' q s').eval H) := by
    rintro q s _ ⟨rfl, hs⟩
    rw [← e H hH q s hs]
    exact Lift.refl _ fun o ho => ⟨rfl, rfl, hI H hH q s hs o ho⟩
  rw [Sylvanite.Final.Cl.serve_at H x t h, Sylvanite.Final.Cl.serve_at H x t h']
  exact serve_fst_eq (M := M) x t (fun s s' => s = s' ∧ I H s) step A ⟨rfl, hs H⟩

theorem HonestLaws.outLaw {reply again} (h : S.HonestLaws X reply again H) :
    ∃ val, S.OutLaw X false val H ∧ S.OutLaw X true val H := by
  classical
  have key : ∀ k, S.Generated H k → ∀ l ck, May H (S.validate k.2 (some (S.ref k.1))) (l, some ck) →
      Gives H (S.validate k.2 (some (S.ref k.1))) (l, some ck) ∧ S.cref ck = S.ref k.1 := by
    rintro k ⟨s, hs, l', hk⟩ l ck hv
    obtain ⟨l₀, ck₀, g, e⟩ := h.loads s hs l' k.1 k.2 hk
    have : (l, some ck) = (l₀, some ck₀) := by simpa [May, show _ = _ from g] using hv
    cases this; exact ⟨g, e⟩
  have all : ∀ e, S.OutLaw X e (fun k t x =>
      if h : ∃ y, Gives H (S.fn k.2 (S.ref k.1) t x) y then h.choose else none) H := by
    intro e k hk l ck hv t lens l₁ req st h1 l₂ resp h2 l₃ d st' h3
    obtain ⟨g, er⟩ := key k hk l ck hv
    obtain ⟨s, hs, l', hk⟩ := hk
    obtain ⟨r, -, -, a, b⟩ := h.answer s hs l' k.1 k.2 hk l ck g t lens l₁ req st h1
    obtain rfl : resp = r := Option.some.inj (a _ h2)
    obtain rfl : d = _ := Option.some.inj (b _ h3)
    refine ⟨by simp, fun a ha x => ?_⟩
    obtain rfl : a = X.one := by simp at ha; exact ha.2
    have f := h.names.full _ _ _ _ hv t x
    obtain ⟨y, hy⟩ := h.names.det ck X.one t x
    have ex : ∃ y, Gives H (S.fn k.2 (S.ref k.1) t x) y := ⟨y, er ▸ f.symm.trans hy⟩
    rw [ite_self]
    exact (er ▸ f).trans (by simp only [dif_pos ex]; exact ex.choose_spec)
  exact ⟨_, all _, all _⟩

variable {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ}
  {A : M.Adv Srv (Srv.Ans Leak) α}

theorem Costs.fresh (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) :
    S.fresh.Costs { X with } cKey cLoad cBlind cEval cFin cVal :=
  { hC with derive := fun _ _ => Cost.coin .. }

/-- The clients do not depend on how seeds are derived. -/
theorem clients_derive (S : Scheme Q R Leak) (d) (lim) :
    ({ S with derive := d } : Scheme Q R Leak).clients lim = S.clients lim := by
  funext q s
  rcases q with (_ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [clients]
  · rcases s.keys[k]? with _ | _ | k <;> rfl
  · rcases s.sessions[j]? with _ | _ | k <;> rfl

theorem SimCore.fresh {ε} (hs : S.SimCore X M ε) : S.fresh.SimCore { X with } M ε := by
  intro α A qH qL qS qF a b
  have e : (S.fresh.simulated { X with } false).clients ⊤ = (S.simulated X false).clients ⊤ := by
    refine Eq.trans ?_ (clients_derive (S.simulated X false) (fun _ _ => Comp.coin S.seed) ⊤)
    congr 1; simp only [simulated]; congr 1
    funext ⟨a, st⟩ r; congr 1; funext ⟨⟨l, d⟩, st⟩; cases d <;> rfl
  unfold withClients
  rw [e, show S.fresh.clients ⊤ = S.clients ⊤ from clients_derive ..]
  exact hs A _ _ _ _ a b

end Sylvanite.Final.Scheme
