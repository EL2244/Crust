import Gyre.Party.Many.Proof.LinksDefs
import Gyre.Party.Many.Proof.LinksMem
import Gyre.Party.Many.Proof.LinksTr
import Gyre.Party.Bridge.Proof.Seeded
/-! # The links of the real service, read from one uniform table by slot and key -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Function
open scoped ENNReal
open Gyre.Engine (Setup Suite)
open Gyre.Keyed (Key Digest Path Nil closed lawWith_serve_eq)
open Gyre.Records (Primitives Seeds Service Book Slot Tag service serveWith uniformKey)
open Gyre.Records.Typed (In Use fixedly)
open Gyre.Records.Typed.Linking
open Gyre.Records.Typed.Givers (marked path_marked serve_stays)
open Gyre.Party.Bridge (Width wd su mat Seed32 bitsOf bitsEquiv)

section Service
variable {p : Setup} {π : Primitives} {D : Type} {kem : Slot π → π.kem.EK × π.kem.DK} {dg : π.kem.EK → D} {s : Records.Typed.State p π}
  {b₀ : Book p.N π}
theorem slot_missing {σ : Records.Typed.Drawn p π} {P} (h : σ.slot P = none) (a : Slot π) : ¬ ∃ x ∈ σ[a.val]?, P x := by
  simpa using List.find?_eq_none.1 h a (List.mem_finRange a)
theorem wrap_old {z : Seeds p.N π} {b : Book p.N π} {a ek y} (h : ¬ ∃ c ∉ b.shown, (z.kem c).1 = ek) (e : b.wraps.find? (·.1 = (a, ek)) = some y) :
    realSvc z (.wrap a ek) b = .pure (some y.2, b) := by
  simp only [realSvc, service, serveWith, if_neg h, e]; rfl
theorem wrap_new {z : Seeds p.N π} {b : Book p.N π} {a ek} (h : ¬ ∃ c ∉ b.shown, (z.kem c).1 = ek) (e : b.wraps.find? (·.1 = (a, ek)) = none) :
    realSvc z (.wrap a ek) b = (unif Key).bind fun v => .pure (some (π.wrap ek v), { b with wraps := ((a, ek), π.wrap ek v) :: b.wraps }) := by
  simp only [realSvc, service, serveWith, if_neg h, e, π.encaps_eq]; rfl
/-- The ends of a link that a process asks for in a good state. -/
theorem ends_of (g : Good kem dg s b₀) {x} (hx : x ∈ s.procs) {ek t l}
    (k : aim s.seeds (Records.seatOf π x.duty.who.com x.party) x.duty.purpose ek = some (t, l)) :
    (kem l).1 = ek ∧ sender s.seeds (seatsOf s.procs) t l = some x.slot := by
  obtain ⟨i, y, hy, e, q⟩ := aim_some k
  obtain ⟨c, hc, c₁, c₂⟩ := g.slot x hx
  rw [← g.seats hx] at i
  refine ⟨(g.seeds l y hy).2.1.symm.trans e, ?_⟩
  simp only [sender, hy, Option.bind_some]
  rcases r : s.seeds.slot _ with _ | a
  · exact absurd ⟨c, hc, by rw [c₁, c₂]; exact i, by rw [c₂]; exact q⟩ (slot_missing r x.slot)
  · obtain ⟨c', hc', d₁, d₂⟩ := slot_found r
    suffices u : c'.2.1 = x.duty.purpose from
      congrArg some (g.once a x.slot c' hc' c hc ((seatsOf_inj (u ▸ d₁) i).trans c₁.symm) (u.trans c₂.symm))
    split at q
    · next r => rw [if_pos r] at d₂; exact d₂.trans q.symm
    · next r => rw [if_neg r] at d₂; exact Option.some.inj (d₂.symm.trans q)

variable [Fintype D] (gt : (x : In p π) → x.Out) (z : Seeds p.N π) (dg)
/-- The two services, on a table of coins by slot and key, and on coins by link. -/
abbrev hostT (s : Records.Typed.State p π) (c : Slot π × D → Key) :=
  fixedN gt (tabSvc { z with coins := fun a ek => c (a, dg ek), drawn := s.seeds, seat := seatsOf s.procs })
abbrev hostS (k : Tag π.seats × Slot π → Key) := fixedN gt (realSvc (linked z fun t b => k (t, b)))
/-- The books differ in the kept encapsulations alone. -/
def Books (s : Records.Typed.State p π) (b₀ : Book p.N π) (T : Slot π × D → Option Key) (U : Tag π.seats × Slot π → Option Key) (b b' : Book p.N π) : Prop :=
  ∃ w, b' = { b with wraps := w } ∧ (∀ a ∈ b₀.shown, a ∈ b.shown) ∧ Mem z.kem dg s T U w
variable {z dg}
theorem sim_call (g : Good z.kem dg s b₀) (x T U b b') (f : Fair s.seeds s.procs x) (i : Books dg z s b₀ T U b b') :
    Sim T U (hostT dg gt z s · x b) (hostS gt z · x b') fun T' U' r r' => r.1 = r'.1 ∧ Books dg z s b₀ T' U' r.2 r'.2 := by
  obtain ⟨w, rfl, sh, m⟩ := i
  have u (z' : Seeds p.N π) (l c) : uniformKey False z' l c = none := by simp [uniformKey]
  rcases x with x | x
  swap
  · cases x
    case nonce => exact .same (unif Digest) fun _ _ => ⟨rfl, w, rfl, sh, m⟩
    all_goals exact .pure ⟨rfl, w, rfl, sh, m⟩
  cases x
  case wrap a ek =>
    obtain ⟨x, hx, rfl, n, k⟩ := f
    have went := k ▸ g.went hx n
    have shown : ¬ ∃ c ∉ b.shown, (z.kem c).1 = ek := fun ⟨c, hc, e⟩ => by
      by_cases l : c.val < s.seeds.length
      · exact hc (sh c (g.seeds c _ (List.getElem?_eq_getElem l)).2.2)
      · exact g.known x hx ek n c (not_lt.1 l) e
    rcases e : T (x.slot, dg ek) with _ | v
    · obtain ⟨free, new⟩ := m.newWrap went e
      refine (Sim.left e (g := fun _ v => PMF.pure (some (π.wrap ek v), { b with wraps := ((x.slot, ek), π.wrap ek v) :: w })) fun v => ?_).congr
        (fun _ _ => rfl) fun k _ => by exact wrap_new (z := linked z fun t b => k (t, b)) (b := { b with wraps := w }) shown free
      exact (Sim.pure (a := (some (π.wrap ek v), b)) ⟨rfl, _, rfl, sh, new v⟩).congr (fun c a => by rw [← a _ _ (put_self ..)]; rfl) fun _ _ => rfl
    · exact (Sim.pure (a := (some (π.wrap ek v), b)) (b := (some (π.wrap ek v), { b with wraps := w })) ⟨rfl, w, rfl, sh, m⟩).congr
        (fun c a => by rw [← a _ _ e]; rfl) fun k _ => by exact wrap_old (z := linked z fun t b => k (t, b)) (b := { b with wraps := w }) shown (m.known g went e)
  all_goals simp only [hostT, hostS, fixedN, fixedly, tabSvc, realSvc, service, serveWith, linked, u]
  · refine .pure ⟨trivial, w, ?_⟩
    split_ifs <;> exact ⟨rfl, sh, m⟩
  · split_ifs
    · exact .pure ⟨rfl, w, rfl, sh, m⟩
    · simp only [LowBits.fixed_map]
      exact .same _ fun _ _ => ⟨rfl, w, rfl, sh, m⟩
  · exact .pure ⟨rfl, w, rfl, sh, m⟩
  · exact .pure ⟨rfl, w, rfl, fun a ha => List.mem_cons_of_mem _ (sh a ha), m⟩
  · next t l =>
    obtain ⟨x, hx, ek, n, k⟩ := f
    obtain ⟨h₂, h₃⟩ := ends_of g hx k
    have went := k ▸ g.went hx n
    simp only [h₂, h₃, Option.map_some, Option.getD_none]
    have done {T U v} (m : Mem z.kem dg s T U w) (e : T (x.slot, dg ek) = some v) :
        Sim T U (fun c => PMF.pure (some (π.wrap ek (c (x.slot, dg ek))), b))
          (fun c => PMF.pure (some (π.wrap ek (c (t, l))), { b with wraps := w }))
          fun T' U' r r' => r.1 = r'.1 ∧ Books dg z s b₀ T' U' r.2 r'.2 :=
      (Sim.pure (a := (some (π.wrap ek v), b)) (b := (some (π.wrap ek v), { b with wraps := w })) ⟨rfl, w, rfl, sh, m⟩).congr
        (fun c a => by rw [a _ _ e]) fun c a => by rw [a _ _ (m.known g went e)]
    rcases e : T (x.slot, dg ek) with _ | v
    · obtain ⟨free, new⟩ := m.newLink g went e
      exact .both e free fun v => done (new v) (put_self ..)
    · exact done m e
  · exact .pure ⟨rfl, w, rfl, sh, m⟩

variable [Inhabited π.kem.EK] {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {α : Type}
/-- Typed moves from a good state, which all add a key or a process, or none of them. -/
theorem sim_moves (g : Good z.kem dg s b₀) (pub m) {c : Prog (In p π ⊕ Records.Typed.Move p π) (Two In.Out fun _ => Records.Typed.Sent p π) α}
    (hc : Path (fun x => ∀ mv, x = .inr mv → ¬ Adds mv) (fun _ _ => True) (fun _ => True) c ∨
      Path (fun x => ∀ mv, x = .inr mv → Adds mv) (fun _ _ => True) (fun _ => True) c) {T U b'} (i : Books dg z s b₀ T U b₀ b') :
    Sim T U (fun t => lawWith (hostT dg gt z s t) (c.serve (marked enc mat Γ H E pub) (s, m)) b₀)
      (fun k => lawWith (hostS gt z k) (c.serve (marked enc mat Γ H E pub) (s, m)) b')
      fun T' U' r r' => r.1 = r'.1 ∧ Later s r.1.2.1 ∧ Books dg z s b₀ T' U' r.2 r'.2 := by
  have go {ok} {J : Records.Typed.State p π → Prop} (hc : Path ok (fun _ _ => True) (fun _ => True) c) (start : J s) (fin : ∀ t, J t → Later s t)
      (step : ∀ x t, ok x → J t → Path (Fair s.seeds s.procs) (fun _ _ => True) (fun r => J r.2) (Records.Typed.answer enc mat Γ H E pub x t)) :
      Sim T U (fun t => lawWith (hostT dg gt z s t) (c.serve (marked enc mat Γ H E pub) (s, m)) b₀)
        (fun k => lawWith (hostS gt z k) (c.serve (marked enc mat Γ H E pub) (s, m)) b')
        fun T' U' r r' => r.1 = r'.1 ∧ Later s r.1.2.1 ∧ Books dg z s b₀ T' U' r.2 r'.2 := by
    simp only [lawWith_serve_eq]
    refine Sim.map ((Sim.run (I := fun T U u u' => u'.1 = u.1 ∧ J u.1.1 ∧ Books dg z s b₀ T U u.2 u'.2) (fun x T U u u' o k => ?_) hc
      (s := ((s, m), b₀)) (t := ((s, m), b')) ⟨rfl, start, i⟩).mono fun _ _ r r' k => ⟨by rw [k.1, k.2.2.1], fin _ k.2.2.2.1, k.2.2.2.2⟩)
    simp only [under, k.1]
    exact Sim.map ((Sim.run (sim_call gt g) (path_marked (step x u.1.1 o k.2.1)) k.2.2).mono fun _ _ r r' e => ⟨by rw [e.1], by rw [e.1], e.2.1, e.2.2⟩)
  rcases hc with hc | hc
  · refine go (J := fun t => Later s t ∧ t.seeds = s.seeds ∧ t.procs.length = s.procs.length) hc ⟨.refl s, rfl, rfl⟩ (fun _ k => k.1) fun x t o k => ?_
    exact (fair_answer pub x t o).mono (Fair.back k.1 k.2.1 k.2.2) fun r e => ⟨k.1.trans e.later.1, e.later.2.1.trans k.2.1, e.later.2.2.trans k.2.2⟩
  · exact go hc (.refl s) (fun _ k => k) fun x t o k => (fair_opens pub x t o).mono Fair.empty fun r e => k.trans (later_of e)
/-- On any service the keys only grow, and each process stays at its place. -/
theorem later_moves {σ : Type} (h : (x : Service p.N π ⊕ In p π) → σ → PMF (Two Service.Reply In.Out x × σ)) (pub)
    (c : Prog (In p π ⊕ Records.Typed.Move p π) (Two In.Out fun _ => Records.Typed.Sent p π) α) (s b) :
    ∀ r ∈ (lawWith h (c.serve (marked enc mat Γ H E pub) s) b).support, Later s.1 r.1.2.1 := by
  refine lawWith_serve_inv (Inv := fun (t : Records.Typed.State p π × Prop) _ => Later s.1 t.1) (fun x t b k r hr => k.trans ?_) c (.refl s.1)
  have path : Path (fun _ => True) (fun _ _ => True) (fun r => Later t.1 r.2) (Records.Typed.answer enc mat Γ H E pub x t.1) := by
    by_cases a : ∀ mv, x = .inr mv → ¬ Adds mv
    · exact (fair_answer pub x t.1 a).mono (fun _ _ => trivial) fun _ e => e.later.1
    · refine (fair_opens (σ := []) pub x t.1 fun mv e => by_contra fun n => a fun mv' e' => ?_).mono (fun _ _ => trivial) fun _ => later_of
      cases e.symm.trans e'; exact n
  exact ((path_marked path).holds (Inv := fun _ => True) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) trivial r hr).1
end Service

variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
theorem Twin.later {s t : TState p κ K} (w : Twin κ s) (h : Later s t) : Twin κ t := by
  obtain ⟨n, m, ne, x, hx, y, hy, e, b, hb, c, hc, q⟩ := w
  obtain ⟨x', hx', f⟩ := h.2 n x hx; obtain ⟨y', hy', g⟩ := h.2 m y hy
  exact ⟨n, m, ne, x', hx', y', hy', by simp only [Records.Typed.Proc.num, f.1, f.2.1, g.1, g.2.1]; exact e, b, f.2.2.2 b hb, c, g.2.2.2 c hc, q⟩
theorem path_table {α : Type} {ok : TMove p (primitives p κ K) → Prop} (gp : Table) {c : Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K) α}
    (h : Path (fun x => ∀ mv, x = .inl (.inr mv) → ok mv) (fun _ _ => True) (fun _ => True) c) :
    Path (fun x => ∀ mv, x = .inr mv → ok mv) (fun _ _ => True) (fun _ => True) (c.via (onTable κ gp)) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨fun mv e => h.1 mv (by rw [e]), fun r _ => ih r (h.2 r trivial)⟩
    · exact ih _ (h.2 _ trivial)
variable (H E Ends) in
/-- The translator beside the parties with typed inputs, on the host `h`. -/
def hostOn (h : (x : Service p.N (primitives p κ K) ⊕ In p (primitives p κ K)) → TBook p κ K → PMF (Two Service.Reply In.Out x × TBook p κ K)) (gp : Table)
    (pub : Records.Public p.N (primitives p κ K)) (x : Move p) (u : Side p κ K) : PMF (x.Reply × Side p κ K) :=
  (lawWith h ((((answerM κ K wd H E Ends pub x).run u.1).via (onTable κ gp)).serve (marked enc (mat E) su H E pub) u.2.1) u.2.2).map
    fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)
theorem tRun_law (h) (gp : Table) (z : Seeds p.N (primitives p κ K)) (𝒜 : Adversary p) :
    lawWith h (tRun κ H E Ends gp z 𝒜) .empty = (lawWith (hostOn H E Ends h gp z.public) (𝒜 fun j => if j ∈ p.C then [] else z.public j)
      (.empty, (⟨[], [], [], [], []⟩, False), .empty)).map fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  unfold tRun inner
  rw [via_serve, lawWith_serve, lawWith_serve, PMF.map_comp]
  rw [lawWith_congr (h' := hostOn H E Ends h gp z.public) (Inv := fun _ => True) (fun x u _ => ?_) (fun _ _ _ _ _ => trivial) _ trivial]
  · rfl
  · simp only [hostOn, lawWith_serve, PMF.map_comp]
    rfl
/-- A twin stays, and so does the mark. -/
theorem stops_stay (h) (gp : Table) (pub) (x : Move p) (u : Side p κ K) (hu : u.Stops κ) : ∀ r ∈ (hostOn H E Ends h gp pub x u).support, r.2.Stops κ := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine hu.imp (fun hu => ?_) (.imp (fun hu => hu.later (later_moves h pub _ _ _ y hy)) fun hu => serve_stays h _ hu _ y hy)
  have e : (answerM κ K wd H E Ends pub x).run u.1 = ((answerB κ K wd H E Ends pub x).run { u.1 with signed := [] }) >>=
      fun r => pure (r.1, { r.2 with twin := r.2.twin || u.1.twin }) := rfl
  rw [e, via_bind, serve_seq, lawWith_seq] at hy
  obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hw
  simp [hu]
theorem beyond_none {X V A : Type} [Fintype X] [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] (q : A ≃ (X → V)) (f : (X → V) → ℝ≥0∞) :
    beyond (fun _ => none) f = mean (unif A) fun a => f (q a) := (mean_unif_congr q f).symm
theorem links : Links := by
  intro p κ K H E Ends gt gp z dg φ 𝒜
  have key := worth_le (h := fun c => hostR κ H E Ends gt gp { z with coins := fun a ek => c (a, dg ek), drawn := [], seat := fun _ _ => none })
    (h' := fun k => hostOn H E Ends (hostS gt z k) gp z.public) (stop := Side.Stops κ) (stop' := Side.Stops κ)
    (good := fun u => Good z.kem dg u.2.1.1 u.2.2) (φ := fun a u => φ a u.2.1.1) (φ' := fun a u => φ a u.2.1.1)
    (I := fun T U u u' => u'.1 = u.1 ∧ u'.2.1 = u.2.1 ∧ ∃ w, u'.2.2 = { u.2.2 with wraps := w } ∧ Mem z.kem dg u.2.1.1 T U w)
    (fun x T U u u' g i => ?_) (fun T U u u' i => ⟨by simp only [Side.Stops, i.1, i.2.1]; exact id, fun a => by rw [i.2.1]; exact id⟩)
    (fun k => stops_stay _ gp _) (𝒜 fun j => if j ∈ p.C then [] else z.public j) (T := fun _ => none) (U := fun _ => none)
    (s := (.empty, (⟨[], [], [], [], []⟩, False), .empty)) (t := (.empty, (⟨[], [], [], [], []⟩, False), .empty))
    ⟨rfl, rfl, [], rfl, fun _ _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
  · let q : (Fin K → Seed → Seed32) ≃ (Slot (primitives p κ K) × Seed → Key) :=
      (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl _) bitsEquiv)
    refine ((beyond_none q _).symm.trans_le (key.trans_eq (beyond_none (Equiv.curry _ _ _).symm _))).trans (le_of_eq (congrArg _ (funext fun k => ?_)))
    rw [tRun_law, mean_map]
    exact congrArg _ (funext fun r => ind_congr (by simp only [Side.Stops]; tauto))
  · obtain ⟨d, ⟨s, k⟩, b⟩ := u; obtain ⟨_, _, _⟩ := u'; dsimp only at i g; obtain ⟨rfl, rfl, w, rfl, m⟩ := i
    simp only [hostR, hostOn, markedMove]
    refine Sim.map ((sim_moves gt g z.public k ((Ol.answerM z.public x).imp (fun k => path_table gp (k.out _)) fun k => path_table gp (k.out _))
      ⟨w, rfl, fun _ => id, m⟩).mono fun T' U' r r' e => ?_)
    obtain ⟨e, l, w', k, -, m'⟩ := e
    exact ⟨by rw [e], by rw [e], by rw [e], w', k, m'.later l⟩
end Gyre.Party.Many
