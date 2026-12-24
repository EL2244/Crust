import Gyre.Records.Late.Witness.Begin
import Gyre.Records.Late.Proof.Translate
/-! # An honest run of the late game makes a key and moves it to another committee -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows trim Event View Plan Coins Suite Ext header gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Engine (batch keyRest keyRest_eq rhoVec tVec rhoOf tOf keyFinish_eq)
open Gyre.Engine.Witness (Path complete batch_ne_lock)
open Gyre.Reshare (Task tapeClear)
open Gyre.Reshare.Witness (honest mem_honest listing Roomy coef_at)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ} {α : Type}
  {R : Rule κ} {s : State κ}

/-- The kind of a job. -/
def tag : Job κ → ℕ | .keygen _ => 0 | .sign .. => 1 | .reshare .. => 2
/-- All challenges of the table are 1, lists of different kinds of job have unequal digests, and so have names of different batches. -/
structure Plain (F : Format κ) (T : (x : In κ) → x.Out) : Prop where
  draws : ∀ a, NoDraw (F.code a)
  one : ∀ d, T (.challenge d) = Ext.of 1
  apart : ∀ x y M M' o o' k k', tag x ≠ tag y → digest F T (.list x M o k) ≠ digest F T (.list y M' o' k')
  names : ∀ sid sid' V V' rho t, sid ≠ sid' → digest F T (.name sid V rho t) ≠ digest F T (.name sid' V' rho t)
variable (F T) in
/-- The digest names a list of a job of one of these kinds. -/
def Among (K : List ℕ) (sid : κ.Digest) : Prop := ∃ x M o k, tag x ∈ K ∧ sid = digest F T (.list x M o k)
theorem Among.ne (hT : Plain F T) {K sid} (h : Among F T K sid) {x : Job κ} (hx : tag x ∉ K) (M o k) : sid ≠ digest F T (.list x M o k) := by
  obtain ⟨y, M', o', k', hy, rfl⟩ := h
  exact hT.apart _ _ _ _ _ _ _ _ fun e => hx (e ▸ hy)
variable (F Γ H E T ω) in
/-- In a state that honest moves reach, the honest members of `c` hold the points of `s1` under the path `a`, and all processes are in batches of
the kinds `K`. -/
structure Holds (s : State κ) (a : Line κ) (c : Committee p) (s1 : Vec 5 Fq[X]) (K : List ℕ) : Prop where
  later : Later F Γ H E T ω .empty s
  safe : ∀ y ∈ s.first, Safe y.job
  com : a.com = c
  low : ∀ i, (s1 i).natDegree ≤ c.f
  stored : ∀ j ∈ honest c, s.stored j a.name = some ⟨j, a, fun i => (s1 i).eval (c.point j)⟩
  kinds : ∀ y ∈ s.procs, ∃ sid ∈ y.batch.map (·.1), Among F T K sid
theorem kinds_after {K job L ek d pl U} (h : ∀ y ∈ s.procs, ∃ sid ∈ y.batch.map (·.1), Among F T K sid) {s₀ s' : State κ}
    (n₀ : s₀.procs.length = s.procs.length + #(honest job.com)) (old : ∀ k < s.procs.length, s₀.procs[k]? = s.procs[k]?)
    (f : Frame (number job.com s.procs.length) (honest job.com) s₀ s')
    (a : At (number job.com s.procs.length) (honest job.com) s' ((whole F T ω job L ek d s.procs.length pl).Is F T U)) :
    ∀ y ∈ s'.procs, ∃ sid ∈ y.batch.map (·.1), Among F T (tag job :: K) sid := fun y hy => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
  by_cases hlt : i < s.procs.length
  · rw [f.2 i fun j _ => by unfold number; omega, old i hlt] at hi
    obtain ⟨sid, e, x, M, o, k, hx, e'⟩ := h y (List.mem_of_getElem? hi)
    exact ⟨sid, e, x, M, o, k, List.mem_cons_of_mem _ hx, e'⟩
  · have hl : i - s.procs.length < (honest job.com).toList.length := by
      have := (List.getElem?_eq_some_iff.1 hi).1; rw [f.1, n₀] at this; simp; omega
    obtain ⟨x, ex, hx⟩ := a _ (mem_toList.1 (List.getElem_mem hl))
    simp only [number, (nodup_toList _).idxOf_getElem, show s.procs.length + (i - s.procs.length) = i by omega, hi, Option.some.injEq] at ex
    exact ⟨_, by rw [ex, hx.batch]; rfl, job, _, _, _, List.mem_cons_self .., rfl⟩
theorem Holds.new (hT : Plain F T) {a c s1 K} (h : Holds F Γ H E T ω s a c s1 K) {job : Job κ} (hk : tag job ∉ K) (L ek n) :
    ∀ y ∈ s.procs, y.batch.map (·.1) ≠ some (named F T ω job L ek n) := fun y hy e => by
  obtain ⟨sid, e', hs⟩ := h.kinds y hy
  exact hs.ne hT hk _ _ _ (Option.some.inj (e'.symm.trans e))
theorem Holds.lined {a s1 K} {job : Job κ} (h : Holds F Γ H E T ω s a job.com s1 K) (e : job.name = some a.name) :
    (∀ i ∈ honest job.com, (job.name.bind (s.stored i)).map (·.line) = some a) ∧ ∀ s', Mono R s s' → ∀ j ∈ honest job.com,
      ((job.name.bind (s'.stored j)).map (·.s1)).getD 0 = fun i => (s1 i).eval (job.com.point j) :=
  ⟨fun i hi => by rw [e, Option.bind_some, h.stored i hi]; rfl, fun s' m j hj => by rw [e, Option.bind_some, m.stored (h.stored j hj)]; rfl⟩
theorem clear_run (c : Plan Fq[X]) (U V : View p) : (c.run (U ++ V)).1.map (eval 0) = (((c.run U).1.map (eval 0)).run V).1 ∧
    (c.run (U ++ V)).2 = ((c.run U).2 || (((c.run U).1.map (eval 0)).run V).2) := by
  rw [Plan.run_map]
  exact ⟨congrArg (·.1.map (eval (0 : Fq))) (Plan.run_append _ U V), congrArg Prod.snd (Plan.run_append _ U V)⟩
/-- A path from the test to the lock. -/
theorem lock_path (pl : Plan Fq[X]) (τ) {c : Circ Fq α} {rest} (e : pl.map (eval 0) = batch τ c rest) (hc : (c.run.1.map List.length).sum ≤ 16 ^ 6) :
    ∃ U : View p, Path False ((pl.run ([] : View p)).1.map (eval 0)) (pl.run ([] : View p)).2 U ∧ (∀ r, .coin r ∈ U → r = Ext.of 1) ∧
      (pl.run U).1.map (eval 0) = rest c.run.2 ∧ (pl.run U).2 = true := by
  obtain ⟨U, h4, h1, h2, h3⟩ := Reshare.Witness.Leads.path' (p := p) (key := False) (complete τ c rest hc) (batch_ne_lock _ _ _)
  rw [← e, Plan.run_map] at h2 h3
  exact ⟨U, by rw [← e] at h1; exact h1, h4, h3, h2⟩
theorem clear_polys (G : Γ.Good) (job : Job κ) (L base s1) : (onPolys Γ H E ω.1 job L base s1).map (eval 0) =
    program Γ H E (Reshare.size (task job L, listing job.com base) (honest job.com)) (fun i => (s1 i).eval 0)
      (tapeClear ω.1 (task job L, listing job.com base) (honest job.com) (twin ω.1 job L base).h) (task job L).kind :=
  (Reshare.program_eval G H E _ _ _ _ 0).symm
/-- Key generation on a tape that gives `k`: every honest member stores its true share. -/
theorem makes_key (G : Γ.Good) (hT : Plain F T) {c : κ.Context} (hj : Open F (.keygen c) none) (hp : Roomy (κ.com c) (κ.setting c 0) 14488)
    (hl : #(honest (κ.com c)) ≤ p.procs) (ek : κ.Spare) {d : Digests κ} (hd : κ.sized #(honest (κ.com c)) d) {o k}
    (ho : (o.map List.length).sum ≤ 16 ^ 6) (hκ : (keyPrepare fun i => tapeClear ω.1 (task (.keygen c) none, listing (Job.keygen c).com 0) (honest (Job.keygen c).com)
      (twin ω.1 (.keygen c) none 0).h (2944 + i)).run = (o, some k)) :
    ∃ s sid V rho t, ∃ s1 : Vec 5 Fq[X], let a : Line κ := .born (digest F T (.name sid V rho t)) c sid V rho t
      Holds F Γ H E T ω s a (κ.com c) s1 [0] ∧ s.procs.length = #(honest (κ.com c)) ∧ (rho, t) = (keyFinish E k).run.2 ∧
      (fun i => (s1 i).eval 0) = k.s1 ∧ Among F T [0] sid ∧ (∀ x ∈ s.disk, x.line = a) ∧ s.gifts = [] := by
  let pl := onPolys Γ H E ω.1 (.keygen c) none 0 0
  have hn : (honest (κ.com c)).Nonempty := card_pos.1 (by have := hp.ok.2.1.trans hp.quorum; omega)
  obtain ⟨U, pU, cU, h1, h2⟩ := lock_path (p := p) pl _ (rest := keyRest E) ((clear_polys G (.keygen c) none 0 0).trans
    (if_pos (size_ge (job := .keygen c) hp none 0))) (by rw [hκ]; exact ho)
  rw [hκ, keyRest_eq] at h1
  have pth : Path False ((pl.run U).1.map (eval 0)) (pl.run U).2 ([.echoed, .shown (rhoVec k)] : View p) := by
    rw [h1]; exact ⟨⟨_, rfl⟩, ⟨_, _, rfl, .inr nofun⟩, trivial⟩
  have h3 : (pl.run (U ++ [.echoed, .shown (rhoVec k)])).1.map (eval 0) =
      .show (tVec E k (rhoVec k)) [] fun o' => .store (rhoOf (rhoVec k)) (tOf o') k.s1 := by rw [(clear_run pl U _).1, h1]; rfl
  have B := fine (F := F) (T := T) (H := H) (E := E) (ω := ω) G (job := .keygen c) hp nofun none ek d 0 (s1 := 0) (by simp) hn
  have low := B.low.run (U ++ [.echoed, .shown (rhoVec k)])
  generalize hc : (pl.run (U ++ [.echoed, .shown (rhoVec k)])).1 = z at h3
  obtain ⟨v, n, z, rfl⟩ : ∃ v n c', z = .show v n c' := by cases z <;> first | exact ⟨_, _, _, rfl⟩ | cases h3
  simp only [Plan.map, Plan.show.injEq] at h3
  have h4 := congrFun h3.2.2 (v.map (eval 0))
  generalize hz : z (v.map (eval 0)) = y at h4
  obtain ⟨rho, t, s1, rfl⟩ : ∃ rho t s1, y = .store rho t s1 := by cases y <;> first | exact ⟨_, _, _, rfl⟩ | cases h4
  simp only [Plan.map, Plan.store.injEq] at h4
  let b := whole F T ω (.keygen c) none ek d 0 pl
  let V := chain F T b.head (U ++ [.echoed, .shown (rhoVec k)] ++ [.shown (v.map (eval 0))])
  let a : Line κ := .born (digest F T (.name b.sid V rho t)) c b.sid V rho t
  let R : Rule κ := ⟨fun x => x = ⟨x.party, a, fun i => (s1 i).eval ((κ.com c).point x.party)⟩, fun _ => False⟩
  obtain ⟨s₀, l₀, m₀, n₀, old, o₀, a₀⟩ := begin (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) (s := .empty) hT.draws hj hp.quorum hp.cap ek d pl hd
    ((Nat.zero_add _).trans_le hl) (fun _ _ => rfl) nofun
  have K : b.Runs Γ H E R s₀ := runs G (.keygen c) none ek d 0 0 fun _ _ _ _ => by ext; simp [Job.name]
  obtain ⟨s, l, m, f, t', q⟩ := ((follow hT.draws B hT.one U cU (.inl nofun) K o₀ a₀ pU).then fun s m f a =>
    follow hT.draws B hT.one _ (by simp) (.inl nofun) (K.mono m) (o₀.frame f) a pth).then fun s m f a =>
      all_show hT.draws B (K.mono m) (o₀.frame f) hc (fun _ _ _ e => by rw [hz] at e; cases e; exact ⟨c, rfl, fun _ => rfl⟩) a
  have mm := m₀.trans m
  refine ⟨s, b.sid, V, rho, t, s1, ⟨l₀.trans l, fun y hy => (mm.first y hy).resolve_left nofun, rfl, ?_, fun j hj => ?_,
    kinds_after (s := .empty) nofun n₀ old f t'⟩, by rw [f.1, n₀]; simp [State.empty]; rfl, ?_, h4.2.2, ⟨_, _, _, _, List.mem_singleton_self _, rfl⟩,
    fun x hx => congrArg Share.line ((mm.share x hx).resolve_left nofun),
    List.eq_nil_iff_forall_not_mem.2 fun y hy => (mm.gift y hy).elim nofun id⟩
  · have : (Plan.show v n z).Low (κ.com c).f := hc ▸ low
    exact (hz ▸ this.2 _ : (Plan.store rho t s1).Low (κ.com c).f)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (q rho t s1 hz j hj)
    obtain ⟨h₁, h₂, -⟩ := stored_spec hx
    exact hx.trans (congrArg some (h₂ ▸ (mm.share x h₁).resolve_left nofun))
  · rw [keyFinish_eq]
    simp only [Circ.run, Round.value, List.map_nil, List.nil_append, h4.1, h4.2.1, h3.1]

/-- The first process of a batch of honest members has the path of the batch. -/
theorem found {b : Bat κ} {U} (o : Alone b.n b.J b.sid s) (t : At b.n b.J s (b.Is F T U)) (hn : b.J.Nonempty) :
    (s.procs.find? fun x => x.party ∈ b.J ∧ x.job = b.job ∧ x.batch.map (·.1) = some b.sid).bind (·.line) = b.line := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨x, ex, hx⟩ := t j hj
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.procs)
    (p := fun x => decide (x.party ∈ b.J ∧ x.job = b.job ∧ x.batch.map (·.1) = some b.sid))).2
    ⟨x, List.mem_of_getElem? ex, by simp [hx.party, hj, hx.job, hx.batch]⟩)
  obtain ⟨k, ek⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hy)
  have c : y.party ∈ b.J ∧ y.job = b.job ∧ y.batch.map (·.1) = some b.sid := by simpa using List.find?_some hy
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ b.J, b.n i = k := by by_contra! no; exact o k y ek no c.2.2
  obtain ⟨z, ez, hz⟩ := t i hi
  rw [hy, Option.bind_some, Option.some.inj (ek.symm.trans ez), hz.line]
/-- Newcomers take their shares, one after another. -/
theorem receive_all (hF : ∀ a, NoDraw (F.code a)) {b : Bat κ} {U c name old V} {w : Party p → List Fq} {x : Party p → Vec 5 Fq}
    (hk : b.job = .reshare c name) (hL : b.line = some old) (fit : b.job.com.Fit) (hJ : b.J ⊆ honest b.job.com) (hn : b.J.Nonempty)
    (hx : ∀ j, ∀ v : Party p → List Fq, (∀ i ∈ b.J, v i = slice (w i) j) → pick b.job.com b.J v = some (x j))
    (hR : ∀ j, R.share ⟨j, .moved (digest F T (.name b.sid V old.key.1 old.key.2)) old c b.sid V, x j⟩)
    (I : List (Party p)) (hI : ∀ j ∈ I, j ∈ honest (κ.next c)) {s : State κ} (o : Alone b.n b.J b.sid s) (t : At b.n b.J s (b.Is F T U))
    (hg : ∀ i ∈ b.J, s.gift i b.sid V = some (w i)) :
    ∃ s', Later F Γ H E T ω s s' ∧ Mono R s s' ∧ s'.procs = s.procs ∧
      ∀ j ∈ I, (s'.stored j (digest F T (.name b.sid V old.key.1 old.key.2))).isSome := by
  induction I generalizing s with
  | nil => exact ⟨s, .refl, .of rfl, rfl, by simp⟩
  | cons j I ih =>
    have hj := mem_honest.1 (hI j (by simp))
    have hw : s.welcome j b.job b.sid V b.J = some (c, old) := by
      have := found o t hn
      rw [hk] at this fit hJ ⊢
      simp only [State.welcome]
      rw [if_pos ⟨hj.2, hj.1, fit, fun i hi => (mem_honest.1 (hJ hi)).1, fun i hi => .inr (by rw [hg i hi]; rfl)⟩, this, hL]; rfl
    obtain ⟨l, nx⟩ := next_of (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) hF (.receive j b.job b.sid V b.J fun _ => []) (s := s) (v := [1])
      (s' := { s with disk := s.disk ++ [⟨j, .moved (digest F T (.name b.sid V old.key.1 old.key.2)) old c b.sid V, x j⟩] }) (by
        simp only [drive, hw]
        rw [hx j _ fun i hi => by rw [if_neg (mem_honest.1 (hJ hi)).2, hg i hi]; rfl]
        exact ((Ev.hash _).map _).map _)
    have m : Mono R s { s with disk := s.disk ++ [⟨j, .moved (digest F T (.name b.sid V old.key.1 old.key.2)) old c b.sid V, x j⟩], log := l } :=
      ⟨List.prefix_append .., fun k hk => (List.mem_append.1 hk).imp_right fun hk => by rw [List.mem_singleton.1 hk]; exact hR j,
        List.prefix_refl _, fun _ => .inl, fun _ => .inl⟩
    obtain ⟨s', l', m', e, h⟩ := ih (fun i hi => hI i (by simp [hi])) (s := { s with
      disk := s.disk ++ [⟨j, .moved (digest F T (.name b.sid V old.key.1 old.key.2)) old c b.sid V, x j⟩], log := l }) o t hg
    refine ⟨s', .head nx l', m.trans m', e, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (show (State.stored { s with
        disk := s.disk ++ [⟨i, .moved (digest F T (.name b.sid V old.key.1 old.key.2)) old c b.sid V, x i⟩], log := l } i
          (digest F T (.name b.sid V old.key.1 old.key.2))).isSome from
        List.find?_isSome.2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [Line.name]⟩)
      rw [m'.stored hy]; rfl
    · exact h i hi
/-- The honest members of the committee that made a key move it to another committee, whose honest members then hold it. -/
theorem Holds.moves (G : Γ.Good) (hT : Plain F T) {c : κ.Context} {old : Line κ} {s1} (h : Holds F Γ H E T ω s old (κ.com c) s1 [0])
    (hj : Open F (.reshare c old.name) (some old)) (hp : Roomy (κ.com c) (κ.setting c (2 * (κ.next c).f + 2)) (1280 * (κ.next c).f))
    (fit : (κ.com c).Fit) (fit' : (κ.next c).Fit) (hl : s.procs.length + #(honest (κ.com c)) ≤ p.procs) (ek : κ.Spare) {d : Digests κ}
    (hd : κ.sized #(honest (κ.com c)) d) {sid V} (hs : Among F T [0] sid) (hn : old.name = digest F T (.name sid V old.key.1 old.key.2))
    (disk : ∀ x ∈ s.disk, x.line = old) (gifts : s.gifts = []) :
    ∃ s' name sid' V', ∃ s2 : Vec 5 Fq[X], Holds F Γ H E T ω s' (.moved name old c sid' V') (κ.next c) s2 [2, 0] ∧
      s'.procs.length = s.procs.length + #(honest (κ.com c)) ∧ ∀ i, (s2 i).eval 0 = (s1 i).eval 0 := by
  let job : Job κ := .reshare c old.name
  let τ := tapeOf ω.1 job (some old) s.procs.length
  let pl := onPolys Γ H E ω.1 job (some old) s.procs.length s1
  let b := whole F T ω job (some old) ek d s.procs.length pl
  let W := chain F T b.head [.echoed, .echoed]
  let a : Line κ := .moved (digest F T (.name b.sid W old.key.1 old.key.2)) old c b.sid W
  let v := (List.finRange p.N).flatMap (Reshare.gift (κ.next c) s1 τ)
  let Q (j : Party p) (k : Fin (5 * 256)) : Fq[X] := s1 k + ∑ e ∈ range (κ.next c).f, (κ.next c).point j ^ (e + 1) • τ (1280 * e + k)
  let s2 : Vec 5 Fq[X] := fun i => C ((s1 i).eval 0) + ∑ e ∈ range (κ.next c).f, monomial (e + 1) ((τ (1280 * e + i)).eval 0)
  let R : Rule κ := ⟨fun x => x = ⟨x.party, a, fun i => (s2 i).eval ((κ.next c).point x.party)⟩,
    fun y => y.2 = v.map (eval ((κ.com c).point y.1.1))⟩
  have many := hp.ok.2.1.trans hp.quorum
  have ne : (honest (κ.com c)).Nonempty := card_pos.1 (by omega)
  obtain ⟨k₁, k₂⟩ := h.lined (R := R) (job := job) rfl
  obtain ⟨s₀, l₀, m₀, n₀, old₀, o₀, a₀⟩ := begin (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) (s := s) hT.draws hj hp.quorum hp.cap ek d pl hd
    hl k₁ (h.new hT (job := job) (by simp [job, tag]) _ _ _)
  have B := fine (F := F) (T := T) (H := H) (E := E) (ω := ω) G (job := job) hp (fun _ _ e => (Job.reshare.inj e).1 ▸ fit') (some old) ek d s.procs.length h.low ne
  have K : b.Runs Γ H E R s₀ := (runs G job (some old) ek d _ s1 k₂).mono m₀
  have hs' := size_ge (job := job) hp (some old) s.procs.length
  have e₀ : pl = Reshare.moveRest v := if_pos hs'
  obtain ⟨s₁, l₁, m₁, f₁, a₁, q⟩ := (follow (ω := ω) hT.draws B hT.one [.echoed, .echoed] (by simp) (.inr (by simp)) K o₀ a₀
    (by change Path False ((pl.run []).1.map _) (pl.run []).2 _; rw [e₀]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩)).then fun s m f a =>
      all_gift hT.draws B (K.mono m) (v := v) (c := .stop) rfl (by change (pl.run _).1 = _; rw [e₀]; rfl) (fun _ => rfl) a
  have deg (j k) : (Q j k).natDegree ≤ (κ.com c).f := (natDegree_add_le _ _).trans (max_le (h.low k)
    (natDegree_sum_le_of_forall_le _ _ fun e _ => (natDegree_smul_le _ _).trans (tapeOf_at ω.1 job _ _ j _).1))
  obtain ⟨s₂, l₂, m₂, p₂, q₂⟩ := receive_all (Γ := Γ) (H := H) (E := E) (ω := ω) (R := R) hT.draws (b := b) (V := W)
    (w := fun i => v.map (eval ((κ.com c).point i))) (x := fun j i => (s2 i).eval ((κ.next c).point j)) rfl rfl fit subset_rfl ne
    (fun j u hu => by
      refine (Reshare.pick_unique (c := κ.com c) (P := fun k e => (Q j k).coeff e) hp.ok (fun i hi => (mem_honest.1 hi).1) subset_rfl many
        (Nat.le_add_right _ _) fun k => ⟨?_, fun i hi => ?_⟩).trans (congrArg some (funext fun k => ?_))
      · funext e; simp only [Committee.cut]; split
        · rfl
        · exact (coeff_eq_zero_of_natDegree_lt (by have := deg j k; omega)).symm
      · rw [hu i hi, coef_at _ ((deg j k).trans hp.ok.2.2.2.1)]; exact (Reshare.slice_gift _ _ _ _ j k).symm
      · simp only [Fin.val_zero, coeff_zero_eq_eval_zero, Q, s2, eval_add, eval_C, eval_finsetSum, eval_monomial, eval_smul, smul_eq_mul]
        exact congrArg _ (sum_congr rfl fun e _ => mul_comm _ _))
    (fun _ => rfl) (honest (κ.next c)).toList (fun _ => mem_toList.1) (o₀.frame f₁) a₁ fun i hi => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (q i hi)
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hu
      have e : y.1 = (i, b.sid, W) := by simpa using List.find?_some hy
      have := ((m₀.trans m₁).gift y (List.mem_of_find?_eq_some hy)).resolve_left (by simp [gifts])
      exact hu.trans (congrArg some (this.trans (by rw [e])))
  have mm := m₀.trans (m₁.trans m₂)
  refine ⟨s₂, a.name, b.sid, W, s2, ⟨h.later.trans (l₀.trans (l₁.trans l₂)), fun y hy => (mm.first y hy).elim (h.safe y) id, rfl, fun i => ?_, fun j hj => ?_,
    p₂ ▸ kinds_after h.kinds n₀ old₀ f₁ a₁⟩, by rw [p₂, f₁.1, n₀]; rfl, fun i => by simp [s2, eval_finsetSum]⟩
  · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_monomial_le _).trans (mem_range.1 hk)))
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (q₂ j (mem_toList.2 hj))
    obtain ⟨h₁, h₂, h₃⟩ := stored_spec hx
    refine hx.trans (congrArg some (h₂ ▸ (mm.share x h₁).resolve_left fun h₀ => ?_))
    rw [disk x h₀, hn] at h₃
    exact hT.names _ _ _ _ _ _ (hs.ne hT (x := job) (by simp [job, tag]) _ _ _) h₃
end Gyre.Records.Late.Witness
