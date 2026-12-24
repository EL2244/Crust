import Sylvanite.Proof.Math.Leak.ExtraClients
/-! Games against servers that leak more are games of the told adversary. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {H : ∀ q, R q}
  {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {α : Type} {S : Scheme Q R Leak}

structure SrvRel (s' : (S.addLeak E).Servers) (τ : Srvs) (s : S.Servers) : Prop where
  keys : s'.keys = s.keys.map (Option.map fun k => (k, k.2))
  pub : τ.1 = s.keys.map (Option.map fun k => (k.2, S.ref k.1))
  masters : s'.masters = s.masters
  labels : s'.labels = s.labels
  sessions : s.sessions = s'.sessions.map (Option.map Prod.fst)
  marks : τ.2 = s'.sessions.map (Option.map Prod.snd)

theorem SrvRel.init : SrvRel (S := S) (E := E) {} ([], []) {} := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eval_pure_map {α β : Type} {u : α → β} {a b} (h : b = u a) :
    (pure b : Comp Q R β).eval H = ((pure a : Comp Q R α).eval H).map u := h ▸ (PMF.pure_map ..).symm

section
variable (hE : ∀ v, Gives H (E v) (e v))
include hE

theorem eval_request (k : S.SK × Bytes) (pk t xs) :
    ((S.addLeak E).request k pk t xs).eval H = ((S.request k.1 pk t xs).eval H).map fun o =>
      (fill ([View.load (.full pk (some (S.ref k.1))), .blind t.length (xs.map List.length)].map e) o.1,
        o.2.map (Prod.map id (·, t.length, xs.map List.length, false))) := by
  simp only [request, eval_bind, eval_completed hE, PMF.bind_map, PMF.map_bind]
  congr 1; funext ⟨l, o⟩
  cases o
  · exact eval_pure_map rfl
  · simp only [Function.comp, eval_map, eval_completed hE, PMF.map_comp]; rfl

theorem eval_session (k : S.SK × Bytes) (t xs) :
    ((S.addLeak E).session k k.2 t xs).eval H = ((S.session k.1 k.2 t xs).eval H).map fun o =>
      (fill ([View.load (.full k.2 (some (S.ref k.1))), .blind t.length (xs.map List.length),
        .request k.2 t (o.2.1.getD []),
        .finalize (t.length, xs.map List.length, false) (o.2.2.1.getD [])].map e) o.1, o.2) := by
  have len : ∀ o ∈ ((S.request k.1 k.2 t xs).eval H).support, o.2.isSome → ∃ a b, o.1 = [a, b] := by
    intro o ho hs
    simp only [request, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨l, _ | ck⟩, -, ho⟩ := ho
    · obtain rfl : o = _ := by simpa using ho
      cases hs
    · simp only [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨r, -, rfl⟩ := ho; exact ⟨_, _, rfl⟩
  have short : ∀ o ∈ ((S.request k.1 k.2 t xs).eval H).support, o.1.length ≤ 2 := by
    intro o ho
    simp only [request, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨l, _ | ck⟩, -, ho⟩ := ho
    · obtain rfl : o = _ := by simpa using ho
      simp
    · simp only [eval_map, PMF.mem_support_map_iff] at ho
      obtain ⟨r, -, rfl⟩ := ho; simp
  simp only [Scheme.session, eval_bind, eval_request hE, PMF.bind_map, PMF.map_bind]
  refine bind_congr_support _ fun ⟨l, o⟩ ho => ?_
  rcases o with _ | ⟨req, st⟩
  · have := short _ ho
    refine eval_pure_map ?_
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rfl
    · rfl
    · rfl
    · simp at this
  · obtain ⟨a, b, rfl⟩ := len _ ho rfl
    simp only [Function.comp, Option.map, Prod.map, id, eval_bind, eval_completed hE, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨l₂, resp⟩
    cases resp
    · exact eval_pure_map rfl
    · simp only [Function.comp, eval_bind, eval_map, eval_completed hE, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      congr 1; funext o
      exact eval_pure_map rfl

omit hE in
theorem SrvRel.onKey {β β' : Type} {s' τ s} (h : SrvRel (S := S) (E := E) s' τ s) (i) (u : β → β') {d d'} (hd : d' = u d)
    {c' : S.SK × Bytes → Bytes → Comp Q R β'} {c : S.SK → Bytes → Comp Q R β}
    (hc : ∀ k : S.SK × Bytes, τ.key i = (k.2, S.ref k.1) → (c' k k.2).eval H = ((c k.1 k.2).eval H).map u) :
    Lift (fun o' o => o'.1 = u o.1 ∧ o'.2 = s' ∧ o.2 = s) 0
      (((S.addLeak E).onKey s' i d' c').eval H) ((S.onKey s i d c).eval H) := by
  have hk : τ.key i = (((s.keys[i]?).join.map fun k => (k.2, S.ref k.1))).getD default := by
    simp only [Srvs.key, h.pub, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases s.keys[i]? with _ | _ | _ <;> rfl
  unfold Scheme.onKey
  rw [h.keys, List.getElem?_map]
  rcases hx : s.keys[i]? with _ | _ | k
  · exact Lift.pure ⟨hd, rfl, rfl⟩
  · exact Lift.pure ⟨hd, rfl, rfl⟩
  · rw [hx] at hk
    simp only [Option.map, eval_map, hc k hk, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩

theorem srv_step (q) {s' τ s} (h : SrvRel (S := S) (E := E) s' τ s) :
    Lift (fun o' o => o'.1 = srv.attach q ((srv.views q o.1 τ).map e) o.1 ∧
        SrvRel o'.2 (srv.next q o.1 τ) o.2) 0
      (((S.addLeak E).servers q s').eval H) ((S.servers q s).eval H) := by
  have keep {β β' : Type} {u : β → β'} {p' p} (x : Lift (fun (o' : β' × _) (o : β × _) => o'.1 = u o.1 ∧ o'.2 = s' ∧ o.2 = s) 0 p' p) :
      Lift (fun o' o => o'.1 = u o.1 ∧ SrvRel (S := S) (E := E) o'.2 τ o.2) 0 p' p :=
    x.mono (fun _ _ ⟨a, b, c⟩ => ⟨a, b ▸ c ▸ h⟩) le_rfl
  cases q with
  | key src =>
    have ns : Lift (fun o' o => o'.1 = o.1 ∧ SrvRel (S := S) (E := E) o'.2 τ o.2) 0
        (((S.addLeak E).newSeed src s').eval H) ((S.newSeed src s).eval H) := by
      rcases src with _ | ⟨j, l⟩
      · simp only [Scheme.newSeed, eval_map, eval_coin]
        exact Lift.of_map _ _ _ fun c _ => ⟨rfl, h⟩
      · simp only [Scheme.newSeed, h.labels, h.masters]
        split_ifs
        · exact Lift.pure ⟨rfl, h⟩
        · simp only [eval_bind, eval_coin]
          refine Lift.bind_same _ fun ⟨m, ms⟩ _ => Lift.bind_same _ fun x _ => ?_
          exact Lift.pure ⟨rfl, { h with masters := rfl, labels := rfl }⟩
    simp only [servers, eval_bind]
    refine Lift.bind0 ns ?_
    rintro ⟨_ | x, s'⟩ - ⟨_, s⟩ ⟨⟨⟩, h⟩
    · exact Lift.pure ⟨rfl, { h with keys := by simp [show s'.keys = _ from h.keys], pub := by simp [srv, show τ.1 = _ from h.pub] }⟩
    · simp only [eval_bind, eval_map, eval_completed hE, PMF.bind_map, PMF.map_comp]
      refine Lift.bind_same _ fun ⟨l, k⟩ _ => Lift.pure ⟨?_, { h with keys := by simp [show s'.keys = _ from h.keys], pub := by simp [srv, show τ.1 = _ from h.pub] }⟩
      cases k <;> rfl
  | corrupt i =>
    simp only [servers]
    refine keep (h.onKey (H := H) i id ?_ fun k _ => ?_)
    exacts [rfl, (PMF.map_id _).symm]
  | upkeep i =>
    simp only [servers]
    refine keep (h.onKey i (fun r => srv.attach (.upkeep i) ([View.upkeep (τ.key i).1 (τ.key i).2].map e) r) ?_ fun k hk => ?_)
    · rfl
    · simp only [eval_map, eval_completed hE, PMF.map_comp, hk]; rfl
  | eval i t r =>
    simp only [servers]
    refine keep (h.onKey i (fun o => srv.attach (.eval i t r) ([View.request (τ.key i).1 t r].map e) o) ?_ fun k hk => ?_)
    · rfl
    · simp only [eval_map, eval_completed hE, PMF.map_comp, hk]; rfl
  | value i t x =>
    simp only [servers]
    refine keep (h.onKey i (fun o => srv.attach (.value i t x) ([View.value t.length x.length].map e) o) ?_ fun k hk => ?_)
    · rfl
    · simp only [eval_map, eval_completed hE, PMF.map_comp]; rfl
  | check i t x y =>
    simp only [servers]
    refine keep (h.onKey i (fun o => srv.attach (.check i t x y) ([View.check t.length x.length y.length].map e) o) ?_ fun k hk => ?_)
    · rfl
    · simp only [eval_map, eval_completed hE, PMF.map_comp]; rfl
  | session i t xs v =>
    simp only [servers]
    let u := fun o : (Srv.session i t xs v).Ans Leak =>
      (fill ((Tell.session τ i t (xs.map List.length) o.2.1 o.2.2.1).map e) o.1, o.2)
    refine keep (u := u) (h.onKey i u ?_ fun k hk => ?_)
    · rfl
    · simp only [eval_map, eval_session hE, PMF.map_comp, u, Tell.session, opening, hk]; rfl
  | start i t xs =>
    simp only [servers, eval_bind]
    refine Lift.bind0 (h.onKey (H := H) i (fun o : List Leak × Option (Bytes × S.St) => (fill ((opening τ i t (xs.map List.length)).map e) o.1,
      o.2.map (Prod.map id (·, t.length, xs.map List.length, false)))) (d := ([], none)) rfl
      (c' := fun sk pk => (S.addLeak E).request sk pk t xs) (c := fun sk pk => S.request sk pk t xs) fun k hk => by
        simp only [eval_request hE, opening, hk]) ?_
    rintro ⟨⟨l, o⟩, _⟩ - ⟨⟨l', o'⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
    have h1 := h.sessions
    dsimp only at h1
    refine Lift.pure ⟨?_, { h with sessions := ?_, marks := ?_ }⟩ <;> cases o' <;>
      simp [srv, started, h1, h.marks]
  | finish j r =>
    simp only [servers, h.sessions, List.getElem?_map]
    rcases hx : s'.sessions[j]? with _ | _ | st
    · exact Lift.pure ⟨rfl, h⟩
    · exact Lift.pure ⟨rfl, h⟩
    · have hm : τ.2.getD j none = some st.2 := by
        simp [h.marks, List.getD_eq_getElem?_getD, hx]
      simp only [Option.map, eval_map, eval_completed hE, PMF.map_comp]
      refine Lift.of_map _ _ _ fun o _ => ⟨?_, { h with sessions := ?_, marks := ?_ }⟩
      · simp only [srv, closing, hm]; rfl
      · simp [List.map_set]
      · simp only [srv, closed, hm]; simp [h.marks, List.map_set]
end

/-- `Teller.lift` at each state of the model. -/
theorem Teller.lift_at {G σ σ' : Type} {Ans : Type → G → Type} (T : Teller G Ans) (hM : M.Fixed H)
    (hE : ∀ v, Gives H (E v) (e v)) {g' g} {Φ : σ' → T.τ → σ → Prop}
    (h : T.Steps (M := M) e g' g Φ) (A : M.Adv G (Ans Leak') α) {s' s} (hs : Φ s' T.init s) (t) :
    Lift (fun o' o => o'.1.1 = o.1.1 ∧ (∃ τ, Φ o'.1.2 τ o.1.2) ∧ o'.2 = o.2) 0
      ((drive g' A s').run M.step t) ((drive g (T.told E A) s).run M.step t) := by
  rw [T.told_eq, drive_map, drive_wrap, run_map, run_map, PMF.map_comp]
  have := drive_lift (g := g') (g' := through (T.tell E M) g) (fun s' s => Φ s' s.1 s.2)
    (fun q s' s t hs => by
      rw [T.run_through hM hE]
      exact Lift.map_right (h q s' s.1 s.2 t hs)) A (s := s') (s' := (T.init, s)) hs t
  exact Lift.map_right (this.mono (fun a b h => ⟨h.1, ⟨_, h.2.1⟩, h.2.2⟩) le_rfl)

section fixed
variable (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v))
include hM hE

theorem srv_run (q) {s' τ s} (h : SrvRel (S := S) (E := E) s' τ s) (t) :
    Lift (fun o' o => o'.1.1 = srv.attach q ((srv.views q o.1.1 τ).map e) o.1.1 ∧
        SrvRel o'.1.2 (srv.next q o.1.1 τ) o.1.2 ∧ o'.2 = o.2) 0
      ((hon ((S.addLeak E).servers q s') : M.Prog _).run M.step t) ((hon (S.servers q s) : M.Prog _).run M.step t) :=
  (hM.lift_hon (srv_step hE q h) t).mono (fun _ _ x => ⟨x.1.1, x.1.2, x.2⟩) le_rfl

theorem real_told_fixed (A : M.Adv Srv (Srv.Ans Leak') α) :
    (S.addLeak E).real A = S.real (srv.told E A) := by
  simp only [real, serve_eq_drive, run_map']
  exact Lift.eq_of (srv.lift hM hE (Φ := SrvRel) (fun q _ _ _ t h => srv_run hM hE q h t) A SrvRel.init)
    fun _ _ x => x.1

omit hM hE in
theorem note_attach (b q fs) (r : Srv.Ans Leak q) :
    (S.addLeak E).note b q (srv.attach q fs r) = S.note b q r := by cases q <;> rfl

theorem noted_run (q b) {s' τ s} (h : SrvRel (S := S) (E := E) s' τ s) (t) :
    Lift (fun o' o => o'.1.1.1 = srv.attach q ((srv.views q o.1.1.1 τ).map e) o.1.1.1 ∧ o'.1.1.2 = o.1.1.2 ∧
        o.1.1.2 = S.note b q o.1.1.1 ∧ SrvRel o'.1.2 (srv.next q o.1.1.1 τ) o.1.2 ∧ o'.2 = o.2) 0
      ((drive (fun q s => hon ((S.addLeak E).servers q s)) ((S.addLeak E).noted (M := M) q b) s').run M.step t)
      ((drive (fun q s => hon (S.servers q s)) (S.noted (M := M) q b) s).run M.step t) := by
  simp only [noted, drive_map, drive_call, run_map]
  exact Lift.map_iff ((srv_run hM hE q h t).mono
    (fun _ _ x => ⟨x.1, by simp only [x.1, note_attach], rfl, x.2⟩) le_rfl)

theorem checks_run (i t) (l : List (Bytes × Bytes)) {s' τ s} (h : SrvRel (S := S) (E := E) s' τ s) (m) :
    Lift (fun o' o => o'.1.1 = o.1.1 ∧ SrvRel o'.1.2 τ o.1.2 ∧ o'.2 = o.2) 0
      ((drive (fun q s => hon ((S.addLeak E).servers q s)) (every (l.map fun io => Prod.snd <$>
        call (M := M) (RG := Srv.Ans Leak') (.check i t io.1 io.2))) s').run M.step m)
      ((drive (fun q s => hon (S.servers q s)) (every (l.map fun io => Prod.snd <$>
        call (M := M) (RG := Srv.Ans Leak) (.check i t io.1 io.2))) s).run M.step m) := by
  induction l generalizing s' s m with
  | nil => exact Lift.pure ⟨rfl, h, rfl⟩
  | cons a l ih =>
    simp only [List.map_cons, every_cons, drive_bind, drive_map, drive_call, run_bind, run_map, PMF.bind_map]
    refine Lift.bind0 (srv_run hM hE (.check i t a.1 a.2) h m) ?_
    rintro ⟨⟨r', s'⟩, m⟩ - ⟨⟨r, s⟩, _⟩ ⟨⟨⟩, h, ⟨⟩⟩
    refine Lift.bind0 (ih h m) ?_
    rintro ⟨⟨b, s'⟩, m⟩ - ⟨⟨_, s⟩, _⟩ ⟨⟨⟩, h, ⟨⟩⟩
    exact Lift.pure ⟨rfl, h, rfl⟩

theorem omu_told_fixed (A : M.Adv Srv (Srv.Ans Leak') Forgery) :
    (S.addLeak E).real ((S.addLeak E).omu A) = S.real (S.omu (srv.told E A)) := by
  simp only [real, serve_eq_drive, run_map']
  refine Lift.eq_of (Φ := fun o' o => o'.1 = o.1) (run_lift_of fun t => ?_) fun _ _ x => x
  simp only [omu, drive_bind, drive_wrap, run_bind, run_map, PMF.bind_map]
  refine Lift.bind0 (srv.lift_at hM hE (Φ := fun s' τ s => s'.1 = s.1 ∧ SrvRel s'.2 τ s.2) ?_ A ⟨rfl, SrvRel.init⟩ t) ?_
  · rintro q ⟨b, s'⟩ τ ⟨_, s⟩ t ⟨⟨⟩, h⟩
    simp only [through, run_map]
    exact Lift.map_iff ((noted_run hM hE q b h t).mono (fun _ _ x => ⟨x.1, ⟨x.2.1, x.2.2.2.1⟩, x.2.2.2.2⟩) le_rfl)
  · rintro ⟨⟨f, b, s'⟩, m⟩ - ⟨⟨_, _, s⟩, _⟩ ⟨⟨⟩, ⟨τ, ⟨⟩, h⟩, ⟨⟩⟩
    by_cases c : S.OneMore b f
    · have c' : (S.addLeak E).OneMore b f := c
      simp only [Function.comp, if_pos c, if_pos c']
      exact (checks_run hM hE _ _ _ h m).mono (fun _ _ x => x.1) le_rfl
    · have c' : ¬ (S.addLeak E).OneMore b f := c
      simp only [Function.comp, if_neg c, if_neg c']
      exact Lift.pure (a := ((false, s'), m)) (b := ((false, s), m)) rfl

omit hM hE in
theorem fill_append {fs gs : List (Leak → Leak')} {l : List Leak} (h : l.length ≤ fs.length) :
    fill (fs ++ gs) l = fill fs l := by
  induction fs generalizing l with
  | nil => obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); simp [fill]
  | cons f fs ih => cases l with
    | nil => simp [fill]
    | cons a l => simpa [fill] using ih (by simpa using h)

omit hM hE in
theorem session_short (i t xs v) (s : S.Servers) :
    ∀ o ∈ ((S.servers (.session i t xs v) s).eval H).support, o.1.1.length ≤ 4 := by
  intro o ho
  simp only [servers, Scheme.onKey] at ho
  split at ho
  · simp only [eval_map, PMF.mem_support_map_iff, Scheme.session, request, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨_, ⟨r, ⟨⟨l, o⟩, ⟨⟨l₀, _ | ck⟩, -, h1⟩, h2⟩, rfl⟩, rfl⟩ := ho
    · obtain ⟨rfl, rfl⟩ : l = _ ∧ o = _ := by simpa using h1
      obtain rfl : r = _ := by simpa using h2
      simp
    · simp only [eval_map, PMF.mem_support_map_iff] at h1
      obtain ⟨⟨a, _ | ⟨req, st⟩⟩, -, ⟨⟩⟩ := h1
      · obtain rfl : r = _ := by simpa using h2
        simp
      · simp only [eval_bind, PMF.mem_support_bind_iff] at h2
        obtain ⟨⟨l₂, _ | resp⟩, -, h2⟩ := h2
        · obtain rfl : r = _ := by simpa using h2
          simp
        · simp only [eval_bind, PMF.mem_support_bind_iff] at h2
          obtain ⟨_, -, h2⟩ := h2
          obtain rfl : r = _ := by simpa using h2
          simp
  · obtain rfl : o = _ := by simpa using ho
    simp

theorem pop1_told_fixed (b) (A : M.Adv Pop1 (Pop1.Ans Leak') α) :
    (S.addLeak E).real (Prod.fst <$> wrap (trans b) A ()) =
      S.real (Prod.fst <$> wrap (trans b) (pop1.told E A) ()) := by
  simp only [real, serve_eq_drive, drive_map, drive_wrap, run_map', PMF.map_comp]
  refine Lift.eq_of (pop1.lift hM hE (Φ := fun s' τ s => SrvRel s'.2 τ s.2) ?_ A SrvRel.init) fun _ _ x => x.1
  rintro (q | ⟨i, t, x₀, x₁⟩) ⟨_, s'⟩ τ ⟨_, s⟩ m h
  · simp only [through, Scheme.trans, drive_map, drive_call, run_map, PMF.map_comp]
    exact Lift.map_iff (srv_run hM hE q h m)
  · simp only [through, Scheme.trans]
    by_cases c : SameLengths x₀ x₁
    · simp only [c, not_true, if_false, drive_bind, drive_call, run_map, run_bind, PMF.map_bind]
      have l0 : (if b then x₁ else x₀).map List.length = x₀.map List.length := by cases b; exacts [rfl, c.symm]
      have l1 : (if b then x₀ else x₁).map List.length = x₀.map List.length := by cases b; exacts [c.symm, rfl]
      refine Lift.bind0 ((srv_run hM hE (.session i t (if b then x₁ else x₀) true) h m).mono_support (Ψ := fun o' o => _ ∧ o.1.1.1.length ≤ 4)
        fun _ _ o ho x => ⟨x, ?_⟩) ?_
      · rw [hM.hon] at ho
        obtain ⟨o, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact session_short _ _ _ _ _ o h2
      rintro ⟨⟨_, s'⟩, m⟩ - ⟨⟨r, s⟩, _⟩ ⟨⟨⟨⟩, h, ⟨⟩⟩, hl⟩
      refine Lift.bind0 (srv_run hM hE _ h m) ?_
      rintro ⟨⟨_, s'⟩, m⟩ - ⟨⟨r', s⟩, _⟩ ⟨⟨⟩, h, ⟨⟩⟩
      refine Lift.map_iff (Lift.pure ⟨?_, h, rfl⟩)
      simp only [srv, pop1, l0, l1, Option.elim, Option.map, List.map_append]
      rw [fill_append (by simpa [Tell.session, opening] using hl)]
      rfl
    · simp only [c, not_false_eq_true, if_true]
      exact Lift.pure ⟨rfl, h, rfl⟩
end fixed

theorem at_omu {τ} (x : ∀ y : M.E, τ → PMF (M.RE y × τ)) (t) (A : M.Adv Srv (Srv.Ans Leak) Forgery) :
    S.omu (M := M) A = S.omu (M := M.at H x t) A := by
  unfold omu; rw [Extra.at_wrap (H := H) x t]; rfl

section avg
open Extra
variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
  (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v))
include hM hE

theorem real_told (A : M.Adv Srv (Srv.Ans Leak') α) : (S.addLeak E).real A = S.real (srv.told E A) :=
  hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    have := real_told_fixed (S := S) (M := M.at H x t) (.at x t) hE A
    unfold real at this
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_told (H := H) x t]
    exact this

theorem omu_told (A : M.Adv Srv (Srv.Ans Leak') Forgery) :
    (S.addLeak E).real ((S.addLeak E).omu A) = S.real (S.omu (srv.told E A)) :=
  hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    have := omu_told_fixed (S := S) (M := M.at H x t) (.at x t) hE A
    unfold real at this
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_omu (H := H) x t, at_omu (H := H) x t, at_told (H := H) x t]
    exact this

theorem pop1_told (b) (A : M.Adv Pop1 (Pop1.Ans Leak') α) :
    (S.addLeak E).real (Prod.fst <$> wrap (trans b) A ()) =
      S.real (Prod.fst <$> wrap (trans b) (pop1.told E A) ()) :=
  hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    have := pop1_told_fixed (S := S) (M := M.at H x t) (.at x t) hE b A
    have e1 {L} : Scheme.trans (M := M) (Leak := L) b = Scheme.trans (M := M.at H x t) b := by
      funext q u; cases q <;> rfl
    unfold real at this
    rw [at_serve (H := H) x t, at_serve (H := H) x t, at_wrap (H := H) x t, at_wrap (H := H) x t,
      at_told (H := H) x t, e1, e1]
    exact this

theorem told_servers (good A) : ((S.addLeak E).play good M).servers A =
    (S.play good M).servers (srv.told E A) := congrArg (· true) (real_told hM hE A)

theorem told_omu (good A) : ((S.addLeak E).play good M).servers ((S.addLeak E).omu A) =
    (S.play good M).servers (S.omu (srv.told E A)) := congrArg (· true) (omu_told hM hE A)

theorem told_popriv1 (good b A) :
    ((S.addLeak E).play good M).servers (Prod.fst <$> wrap (trans b) A ()) =
      (S.play good M).servers (Prod.fst <$> wrap (trans b) (pop1.told E A) ()) :=
  congrArg (· true) (pop1_told hM hE b A)
end avg

/-! ### Counts -/

/-- A bound on the weight of the views behind a call of the servers. -/
def Srv.heavy (q : Srv) : ℕ := 8 * q.wUpkeep + q.wEval + 9 * q.wSession

theorem srv_heavy {L} (q) (r : Srv.Ans L q) (s) : ((srv.views q r s).map View.weight).sum ≤ q.heavy := by
  cases q <;> simp [srv, Tell.session, opening, closing, View.weight, Srv.heavy, Srv.wUpkeep, Srv.wEval, Srv.wSession]

theorem Within.toldBy {M : Model Bytes (Bridge.RB Bytes Block)} {E : View → Comp Bytes (Bridge.RB Bytes Block) (Leak → Leak')}
    {G : Type} {Ans : Type → G → Type} (T : Teller G Ans) {c : ℕ} (hc : ∀ v, (E v).QBound (c * v.weight))
    {s : G → List Srv} {k : G → List (Cli Unit)}
    (hw : ∀ q (r : Ans Leak q) τ, ((T.views q r τ).map View.weight).sum ≤
      8 * ((s q).map Srv.wUpkeep).sum + ((s q).map Srv.wEval).sum + 9 * ((s q).map Srv.wSession).sum +
        8 * ((k q).map Cli.wLoad).sum)
    {A : M.Adv G (Ans Leak') α} {n} (h : Within A s k n) : Within (T.told E A) s k (n.told c) :=
  ⟨T.hashes hc hw h.hash ((((h.upkeep.smul 8).add h.eval).add (h.session.smul 9)).add (h.load.smul 8)), T.calls h.key,
    T.calls h.upkeep, T.calls h.eval, T.calls h.value, T.calls h.check, T.calls h.session, T.calls h.close,
    T.calls h.load, T.calls h.start, T.calls h.finish⟩

section
variable {M : Model Bytes (Bridge.RB Bytes Block)} {E : View → Comp Bytes (Bridge.RB Bytes Block) (Leak → Leak')}
  {c : ℕ} (hc : ∀ v, (E v).QBound (c * v.weight))
include hc

theorem within_srv {A : M.Adv Srv (Srv.Ans Leak') α} {n} (h : AtServers A n) :
    AtServers (srv.told E A) (n.told c) :=
  h.toldBy srv hc fun q r τ => by simpa [Srv.heavy] using srv_heavy q r τ

theorem within_pop1 {A : M.Adv Pop1 (Pop1.Ans Leak') α} {n} (h : Within A Pop1.calls (fun _ => []) n) :
    Within (pop1.told E A) Pop1.calls (fun _ => []) (n.told c) :=
  h.toldBy pop1 hc fun q r τ => by
    cases q with
    | srv q => exact (srv_heavy q r τ).trans (by simp [Srv.heavy, Pop1.calls])
    | trans => cases r <;> simp [pop1, Tell.session, opening, View.weight, Pop1.calls, Srv.wUpkeep, Srv.wEval, Srv.wSession]

theorem within_pw {m} {A : M.Adv Pw (Pw.Ans Leak') α} {n} (h : Within A Pw.srvCalls Pw.cliCalls n) :
    Within ((Tell.pw m).told E A) Pw.srvCalls Pw.cliCalls (n.told c) :=
  h.toldBy (Tell.pw m) hc fun q r τ => by
    rcases q with q | _ | _ | _ | _ | (_ | _ | _)
    · exact (srv_heavy q r τ.2.1).trans (by simp [Srv.heavy, Pw.srvCalls])
    all_goals simp [Tell.pw, cli, Tell.session, opening, closing, View.weight, Pw.srvCalls, Pw.cliCalls,
      Srv.wUpkeep, Srv.wEval, Srv.wSession, Cli.wLoad]
end

end Sylvanite.Final
