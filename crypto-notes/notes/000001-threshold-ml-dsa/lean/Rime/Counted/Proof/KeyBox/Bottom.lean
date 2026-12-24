import Rime.Counted.Proof.Kem.Via
import Rime.Counted.Proof.KeyBox.Stub
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}
open Rime.Counted.Library.Programs (asking)
open Rime.Counted.Library.Tables (Since)
open Rime.Counted.Kem (outer)
abbrev endPort (θ : Ghost x) (φ : Fees) := asking (dealtPort θ φ) (lowPort θ φ)
def lastAt (a : Val) (j : ℕ) : Cost.Rep (Last x.T) := fun s => boxAt a j s.1
theorem ex_aside [Kem.Fair x] {p : Keygen.Low x.T α} {r : Cost.Rep α} (h : Cost.Ex E δ (lowPort θ (Kem.inner φ 0)) v p r c n) :
    Cost.Ex E δ (endPort θ φ) v (Keygen.side p) r (viaCode c .id Kem.sendOn) (n + 7) := Kem.ex_side h
theorem pads_made (x : Caps) : Made 1000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ (V : Dig) (l : Listing x.G) u w, dig V u → sized (2 ^ 21) l w →
    Cost.Ex E δ (lowPort θ φ) (pair u w) (padsOf V l) (table (many wides 10)) c (7000 + 5 * φ.big) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ V l u w h h' => ?_, ?_⟩
  · have := rowed E; have : Has _ V u := ⟨h⟩; have : Has _ l w := ⟨h'⟩
    have {v i d c n b} [h : Ev E v (V, i, d) (sized b) c n] : Cost.Ex E δ (lowPort θ φ) v (List.ofFn <$> Keygen.cell (T := x.T) (.pad V i d)) (many wides 10) _ _ :=
      ⟨(inferInstance : Cost.Ex E δ (lowPort θ φ) v (call (Sum.inr (Cell.pad V i d))) _ _ _).out.left _ fun r _ _ g =>
        ⟨g.1.1 ▸ many_tight (by simpa using led_le i), g.2⟩⟩
    unfold padsOf
    exact Ex.mono inferInstance Sub.out (by simp only [sizes, wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev sendDown (k : ℕ) (c : Code) : Code := .comp .ask (.pair (.num 0) (.pair (.num k) c))
theorem ex_down {z : Dealt.Call x.T} [Cost.Data β] {y : β} (k : ℕ) (h : Ev E v y (sized b) c n) (g : (dealtPort θ φ).call z (.inl (pair (num k) (code y))))
    (hk : k < 2 ^ 3 := by decide) : Cost.Ex E δ (endPort θ φ) v (Keygen.down z) ((dealtPort θ φ).reply z) (sendDown k c) (n + b + (dealtPort θ φ).fee z + 20) :=
  have := Nat.size_le.2 hk; have := h.size
  (Kem.below (s := b + 5) (h.tag k (y := ()) (r' := fun _ w => w = pair (num k) (code y)) fun _ e => e.1 ▸ rfl) (by
    rintro _ rfl; exact ⟨g, by simp only [Val.size]; omega, le_rfl⟩)).mono (fun _ _ => id) (by omega)
abbrev passOn (k : ℕ) : Code := .comp (.pair (.pair (.num 1) .snd) (.comp .snd .fst)) (.pair .id (sendDown k (.comp .snd .fst)))
theorem ex_passOn {z : Dealt.Call x.T} [Cost.Data β] {y : β} {s : Last x.T} {t u : Val} {r : Cost.Rep (Option z.Reply)} (k : ℕ) (l : (code y).size ≤ b)
    (g : (dealtPort θ φ).call z (.inl (pair (num k) (code y)))) (g' : lastAt a j s t) (e : ∀ o w, (dealtPort θ φ).reply z o w → r (some o) (pair (num 1) w))
    (hk : k < 2 ^ 3 := by decide) : Cost.Ex E δ (endPort θ φ) (pair (pair u (code y)) t) ((fun r => (some r, s)) <$> Keygen.down z) (both r (lastAt a (j + 1))) (passOn k)
      (b + (dealtPort θ φ).fee z + 40) :=
  (ex_map (ex_down (c := .comp .snd .fst) (n := 3) k ⟨_, _, rfl, ⟨rfl, l⟩, le_rfl⟩ g hk) (n' := 8) fun o =>
    ⟨_, _, rfl, ⟨e _ _ o.ok, boxAt.mono g' j.le_succ⟩, le_rfl⟩).mono (fun _ _ => id) (by omega)
theorem ex_elim {Q : Type} {R : Q → Type} {J : Port Q R} {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} {r : Cost.Rep α} {r' c'' n''}
    (h : Ev E v o (maybe r') c n) (h' : Cost.Ex E δ J v p r c' n') (h'' : ∀ z : Cost.Held r', Cost.Ex E δ J (pair v z.w) (f z.a) r c'' n'') :
    Cost.Ex E δ J v (o.elim p f) r (orElse c c'' c') (n + max n' n'' + 11) := Ex.caseOption (·.elim p f) h h' h''
abbrev Finishes (x : Caps) (z : β → Keygen.Op x.T) [Cost.Data β] (ok : β → Prop) (n : Price) (c : Code) : Prop :=
  ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s y t u, ok y → lastAt a j s t →
    Cost.Ex E δ (endPort θ φ) (pair (pair u (code y)) t) (Keygen.finish (T := x.T) x.U x.dl (z y) s) (both ((opPort θ φ).reply (z y)) (lastAt a (j + 1))) c (n.at φ)
theorem piece_made (x : Caps) : Made 600 (Finishes x (fun _ : Unit => .tries) (fun _ => True) { a := 400000, op := 1 }) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s y t u _ g => ?_, ?_⟩
  · have : Has (boxAt a j) s.1 t := ⟨g⟩
    apply Ex.mono (r := both exact (lastAt a (j + 1))) (hr := fun _ _ => id)
    · apply ex_map (ex_down (z := .tries) 1 (y := ()) inferInstance ⟨_, rfl, ⟨⟨rfl, by change 4 ≤ _; omega⟩, trivial⟩, by simp [Val.fst, Dealt.Call.isOra]⟩)
      intro r
      have : Has (maybe (sized 7) : Cost.Rep (Option (Fin 64))) r.a r.w := ⟨r.ok ▸ maybe_code fun _ _ => tight rfl⟩
      exact ev_both ((ev_snd r.ok).tag 1 (y := some r.a) (r' := exact) fun _ e => e ▸ rfl) (Ev.into (r' := boxAt a (j + 1))
        (inferInstance : Ev E _ ({ s.1 with piece := some (r.a.map (·, 0)) } : Box' x.T) _ _ _)) |>.as fun _ => id
    · simp only [dealtPort, port, Price.at, sizes]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem finish_showSi (l) (s : Last x.T) : Keygen.finish (T := x.T) x.U x.dl (.showSi l) s = s.1.image.elim (pure (none, s)) fun z => Keygen.side (typed Seed (call (Sum.inr Cell.si))) >>= fun y =>
    Keygen.side (padsOf z.1 l) >>= fun p => Keygen.down (.deal fun C => if dealer C = some x.dl then z.2.1.getD ((dealtBy x.dl).idxOf C) 0 else (imageAt l p C).getD 0) >>= fun t =>
      pure (some y, { s.1 with si := some y, listed := some l, image := some (z.1, z.2.1.set ((dealtBy x.dl).idxOf x.U) (t.getD 0), z.2.2) }, s.2) := by
  cases h : s.1.image <;> simp only [Keygen.finish, h] <;> rfl
def slotOf (x : Caps) (C : PieceSet x.G) : Option ℕ := if dealer C = some x.dl then some ((dealtBy (G := x.G) x.dl).idxOf C) else none
theorem slot_size [Kem.Fair x] (C : PieceSet x.G) : ∀ k ∈ slotOf x C, (code k).size ≤ 5 := fun k e => by
  unfold slotOf at e; split_ifs at e
  exacts [Option.some.inj e ▸ ten (List.idxOf_le_length.trans (led_le _)), nomatch e]
theorem deals_made (x : Caps) : Made 6000 fun c => ∀ E φ [Lends E x φ] (m : List (Vec 6 Fq)) (l : Listing x.G) (p : Party x.G → List Rime.Wide) u w y,
    many six 10 m u → sized (2 ^ 21) l w → table (many wides 10) p y → Ev E (pair (pair u w) y)
      (fun C => if dealer C = some x.dl then m.getD ((dealtBy (G := x.G) x.dl).idxOf C) 0 else (imageAt l p C).getD 0) (bySets six) c 130000000 := by
  apply Exists.intro; refine ⟨fun E φ L m l p u w y h h' h'' => ?_, ?_⟩
  · have := rowed E; have : Has _ m u := ⟨h⟩; have : Has _ l w := ⟨h'⟩; have : Has _ p y := ⟨h''⟩
    have T (v : Val) : Ev E v (slotOf x) (table (maybe (sized 5))) _ _ := ((ev_fixed (b := 91) (slotOf x) ((Cost.Met.list_size (b := 8) _ fun o e => by
      obtain ⟨C, -, rfl⟩ := List.mem_map.1 e; exact Witness.option_size _ (slot_size C)).trans (by
        have := parts_le (x := x); rw [List.length_map]; change (pieceSets x.G).length * _ + 1 ≤ _; omega))).as fun _ e =>
      e.1 ▸ bySets_of_code fun C => maybe_code fun k g => ⟨rfl, slot_size C k g⟩).comp ((setsIn_made _ _).spec Kem.parties_le _ E _ _)
    have (v : Val) : Source v (slotOf x) := ⟨⟩
    have A : Ev E (pair (pair u w) y) ((sets x.ρ.n (x.ρ.t - 1)).map fun C => (slotOf x C).elim ((imageAt l p C).getD 0) (m.getD · 0)) _ _ _ := inferInstance
    refine Ev.le (Ev.as A fun _ e => ?_) (by decide +kernel)
    refine Eq.mp (congrArg (many six 10 · _) (List.map_congr_left fun C _ => ?_)) (Sub.out _ _ e)
    unfold slotOf; split_ifs <;> rfl
  · exact Sized.out.trans (by decide +kernel)
theorem ex_deal [Lends E x φ] {f : PieceSet x.G → Vec 6 Fq} (h : Ev E v f (bySets six) c n) :
    Cost.Ex E δ (endPort θ φ) v (Keygen.down (.deal f)) (maybe six) (sendDown 2 c) (n + 384021 + φ.op + 20) := have := rowed E
  (ex_down (z := .deal f) 2 ((Ev.into (r' := exact) h).as fun _ => tight) ⟨_, rfl, ⟨⟨rfl, (size_pair (below_size (b := 2) (by decide))
    (Small.out f)).trans (by omega)⟩, trivial⟩, by simp [Val.fst, Dealt.Call.isOra]⟩).mono (fun _ _ e => e ▸ maybe_code fun _ _ => tight rfl) le_rfl
theorem shown_made (x : Caps) : Made 32000 (Finishes x .showSi (fun l => (code l).size ≤ 2 ^ 21) { a := 310000000, cell := 40, big := 5, op := 1 }) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ a j s l t u ok g => ?_, ?_⟩
  · have := rowed E; have := Kem.lends_inner L 0; have : Has (boxAt a j) s.1 t := ⟨g⟩
    have : Var (pair (pair u (code l)) t) l (sized (2 ^ 21)) (.comp .snd .fst) 3 := ⟨fun _ => ⟨_, _, rfl, ⟨rfl, ok⟩, le_rfl⟩⟩
    have I : Ev E (pair (pair u (code l)) t) s.1.image (maybe (imaged (x := x))) _ _ := (inferInstance : Ev E _ s.1.image _ _ _).as fun _ e => by
      have F : ∀ y ∈ s.1.image, _ := g.1.1.choose_spec.2.2.2
      revert e F; cases s.1.image; exacts [fun e _ => e, fun e F => ⟨e.1, e.2, F _ rfl⟩]
    rw [finish_showSi]
    apply Ex.mono (r := both exact (lastAt a (j + 1))) (hr := fun _ _ => id)
    · apply ex_elim I (Ex.pure (h := ⟨_, _, (rfl : run E (.pair (.num 0) .snd) _ = _),
        ⟨rfl, boxAt.mono g j.le_succ⟩, le_rfl⟩)); intro z
      have : Has _ z.a z.w := ⟨z.ok.1⟩
      apply ex_seq (ex_aside inferInstance); intro y
      apply ex_seq (ex_aside (Ex.from (Ev.two (x := z.a.1) (y := l) (r := dig) (r' := sized (2 ^ 21)) Ev.want Ev.want)
        fun _ ⟨_, _, e, p, q⟩ => e ▸ (pads_made x).spec E _ θ δ _ l _ _ p q)); intro p
      apply ex_seq (@ex_deal x E φ θ δ _ _ _ L _ (((Ev.two (x := z.a.2.1) (y := l) (r := many six 10) (r' := sized (2 ^ 21)) Ev.want Ev.want).two
        (ev_snd p.ok)).comp (by rintro _ ⟨_, _, rfl, ⟨_, _, rfl, e, e'⟩, e''⟩; exact (deals_made x).spec E _ _ l p.a _ _ _ e e' e''))); intro o
      have A : Ev E (pair (pair (pair (pair (pair (pair u (code l)) t) z.w) y.w) p.w) o.w) { s.1 with si := some y.a } (boxAt a j) _ _ := inferInstance
      exact Ex.pure (h := ((codeSome (h := (inferInstance : Ev E _ y.a _ _ _))).two (put_image (z := (z.a.1, z.a.2.1.set ((dealtBy (G := x.G) x.dl).idxOf x.U) (o.a.getD 0), z.a.2.2))
        (s := { ({ s.1 with si := some y.a } : Box' x.T) with listed := some l }) (Ev.as (Ev.want (r := imageRep))
          fun _ e => ⟨e, by simpa using z.ok.2.1, z.ok.2.2⟩) (ev_set 13 A (y := some l) (r := maybe (sized (2 ^ 21))) Ev.want))).as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p.1, boxAt.mono q j.le_succ⟩)
    · simp only [dealtPort, port, Price.at, Kem.inner, sizes, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)

def bottomRates (x : Caps) : Rates :=
  { op := more (outer (rates x 13).op 0) 800, call := more (outer (rates x 13).call 0) 100, big := more (outer (rates x 13).big 0) 100, bit₀ := 2, bit₁ := 1
    req := more ((outer (rates x 13).req 0).sup { a := 310000000, β := 1, cell := 40, big := 5, op := 1, req := 1 }) 800 }
abbrev onCall (c : Code) : Code := .comp c (.pair (.comp .snd .fst) .snd)
abbrev ansCode (x : Caps) : Code := let c := onCall (viaCode (ask_made x 13).code .id Kem.sendOn)
  pick (.comp .fst (.comp .snd .fst)) [c, c, sendDown 0 (.comp .snd .fst), sendDown 0 (.comp .snd .fst)] 0
abbrev hostCode (x : Caps) : Code := let c := viaCode (answer_made x 13).code .id Kem.sendOn
  .ite (ap .eq (.comp .fst .fst) (.num 19)) (piece_made x).code (.ite (ap .eq (.comp .fst .fst) (.num 22)) (shown_made x).code
    (.ite (ap .eq (.comp .fst .fst) (.num 24)) (passOn 3) (.ite (ap .eq (.comp .fst .fst) (.num 26)) (passOn 4) (.ite (ap .eq (.comp .fst .fst) (.num 27)) (passOn 5) c))))
theorem ex_tag {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : Cost.Rep α} {i : ℕ} {u t : Val} (k : ℕ) (hi : i < 2 ^ 5)
    (h : i = k → Cost.Ex E δ J (pair (pair (num i) u) t) p r c n) (h' : i ≠ k → Cost.Ex E δ J (pair (pair (num i) u) t) p r c' n) (hk : k < 2 ^ 5 := by decide) :
    Cost.Ex E δ J (pair (pair (num i) u) t) p r (.ite (ap .eq (.comp .fst .fst) (.num k)) c c') (n + 30) := by
  have : Ev E (pair (pair (num i) u) t) i (sized 6) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, below_size hi⟩, le_rfl⟩
  have : Ev E (pair (pair (num i) u) t) k (sized 6) (.num k) 6 := ⟨_, _, rfl, ⟨rfl, below_size hk⟩, below_size hk⟩
  exact ⟨Sim.test (inferInstance : Ev E _ (i = k) _ _ _) (fun m l e => (h e).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩)
    fun m l e => (h' e).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩⟩
theorem at_tag {p : End x.T α} {r : Cost.Rep α} {u t : Val} (i : ℕ) (hi : i < 2 ^ 5) (h : Cost.Ex E δ (endPort θ φ) (pair (pair (num i) u) t) p r
    (if i = 19 then (piece_made x).code else if i = 22 then (shown_made x).code else if i = 24 then passOn 3 else if i = 26 then passOn 4 else
      if i = 27 then passOn 5 else viaCode (answer_made x 13).code .id Kem.sendOn) n) (l : n + 150 ≤ n') :
    Cost.Ex E δ (endPort θ φ) (pair (pair (num i) u) t) p r (hostCode x) n' := by
  have m {k c} (g : Cost.Ex E δ (endPort θ φ) (pair (pair (num i) u) t) p r c n) : Cost.Ex E δ (endPort θ φ) (pair (pair (num i) u) t) p r c (n + k) :=
    g.mono (fun _ _ => id) (by omega)
  refine (ex_tag 19 hi (fun e => m (k := 120) ?_) fun e => ex_tag (n := n + 90) 22 hi (fun e' => m ?_) fun e' => ex_tag (n := n + 60) 24 hi
    (fun e₁ => m ?_) fun e₁ => ex_tag (n := n + 30) 26 hi (fun e₂ => m ?_) fun e₂ => ex_tag 27 hi (fun e₃ => ?_) fun e₃ => ?_).mono (fun _ _ => id) (by omega)
  all_goals simpa only [*, if_true, if_false, Nat.reduceEqDiff] using h
theorem fee_eq {z : Keygen.Op x.T} (h : ¬ z.isOra) : (opPort θ φ).fee z = if opHeavy z then φ.req else φ.op := by
  cases z <;> first | exact absurd rfl h | rfl
theorem outer_zero (p : Price) : p.at (Kem.inner φ 0) = (outer p 0).at φ := by simpa using Kem.outer_at (φ := φ) p 0
theorem req_le : (rates x 13).req.at (Kem.inner φ 0) + 800 ≤ (bottomRates x).req.at φ ∧
    310000000 + φ.β + 40 * φ.cell + 5 * φ.big + φ.op + φ.req + 800 ≤ (bottomRates x).req.at φ := by
  have := le_sup (outer (rates x 13).req 0) { a := 310000000, β := 1, cell := 40, big := 5, op := 1, req := 1 } φ
  simp only [bottomRates, more_at, outer_zero]; refine ⟨by omega, ?_⟩
  have := this.2; simp only [Price.at] at this ⊢; omega
theorem general [L : Lends E x φ] {z : Keygen.Op x.T} {s : Last x.T} {t : Val} (hj : j < 2 ^ 290) (o : ¬ z.isOra) (sv : Served 13 z)
    (h : (opPort θ (Kem.inner φ 0)).call z (.inl w)) (g : lastAt a j s t) : Cost.Ex E δ (endPort θ φ) (pair w t)
      ((fun r => (r.1, r.2, s.2)) <$> Keygen.side (Keygen.answer (T := x.T) x.U x.dl 13 z s.1)) (both ((opPort θ (Kem.inner φ 0)).reply z) (lastAt a (j + 1)))
      (viaCode (answer_made x 13).code .id Kem.sendOn) ((opPort θ ((bottomRates x).at φ)).fee z - 150) ∧ 150 ≤ (opPort θ ((bottomRates x).at φ)).fee z := by
  have := rowed E; have := Kem.lends_inner L 0; have := req_le (x := x) (φ := φ)
  have l : (opPort θ ((rates x 13).at (Kem.inner φ 0))).fee z + 800 ≤ (opPort θ ((bottomRates x).at φ)).fee z := by
    rw [fee_eq o, fee_eq o]; split_ifs
    · exact this.1
    · change Price.at _ _ + _ ≤ Price.at (more _ _) _; rw [more_at, outer_zero]
  exact ⟨⟨(ex_aside ((answer_made x 13).spec E _ θ δ a j s.1 z w t hj o sv h g)).out.left _ fun _ _ _ e => ⟨e.1, by have := e.2; omega⟩⟩, by omega⟩
theorem host_at [L : Lends E x φ] {z : Keygen.Op x.T} {s : Last x.T} {t : Val} (hj : j < 2 ^ 290) (o : ¬ z.isOra)
    (h : (opPort θ ((bottomRates x).at φ)).call z (.inl w)) (g : lastAt a j s t) : Cost.Ex E δ (endPort θ φ) (pair w t) (Keygen.finish (T := x.T) x.U x.dl z s)
      (both ((opPort θ ((bottomRates x).at φ)).reply z) (lastAt a (j + 1))) (hostCode x) ((opPort θ ((bottomRates x).at φ)).fee z) := by
  have := rowed E; have q := (req_le (x := x) (φ := φ)).2
  have G (sv : Served 13 z) (h : (opPort θ (Kem.inner φ 0)).call z (.inl w)) := general (E := E) (δ := δ) hj o sv h g
  obtain ⟨_, e, H, -⟩ := id h
  cases e
  cases z
  case pub => exact absurd rfl o
  all_goals obtain ⟨⟨rfl, l⟩, ok⟩ := H
  case vs => exact ok.elim
  case tries => exact at_tag 19 (by decide) ((piece_made x).spec E φ θ δ a j s () t _ trivial g) (le_trans (by simp only [Price.at]; omega) q)
  case showSi y => exact at_tag 22 (by decide) ((shown_made x).spec E φ θ δ a j s y t _ (le_pair l).2 g) (le_trans (by simp only [Price.at]; omega) q)
  case load i f k =>
    have l := (le_pair (b := 2 ^ 21) l).2
    exact at_tag 24 (by decide) (ex_passOn (z := .load i f k) (y := (i, f, k)) 3 l ⟨_, rfl, ⟨⟨rfl, le_trans (size_pair (below_size (b := 2) (by decide)) l)
      (by omega)⟩, ok⟩, by simp [Val.fst, Dealt.Call.isOra]⟩ g fun _ _ e => congrArg (pair _) e) (le_trans (by change _ + φ.op + _ + _ ≤ _; omega) q)
  case name d y =>
    have l := (le_pair (b := 2 ^ 21) l).2
    exact at_tag 26 (by decide) (ex_passOn (z := .name d y) (y := (d, y)) 4 l ⟨_, rfl, ⟨⟨rfl, le_trans (size_pair (below_size (b := 3) (by decide)) l)
      (by omega)⟩, trivial⟩, by simp [Val.fst, Dealt.Call.isOra]⟩ g fun _ _ e => congrArg (pair _) e) (le_trans (by change _ + φ.op + _ + _ ≤ _; omega) q)
  case request i y b r =>
    have l' : (pair (num 5) (code (i, y, b, r))).size ≤ φ.β + 2 ^ 10 := le_trans (Nat.succ_le_succ (Nat.add_le_add_right
      (show (num 5).size ≤ (num 27).size by decide +kernel) _)) l
    exact at_tag 27 (by decide) (ex_passOn (z := .request i y b r) (y := (i, y, b, r)) 5 (le_pair l').2 ⟨_, rfl, ⟨⟨rfl, l'.trans (by omega)⟩, ok, l'⟩,
      by simp [Val.fst, Dealt.Call.isOra]⟩ g fun _ _ e => ⟨congrArg (pair _) e.1, fun _ p => Option.some.inj p ▸ e.2⟩)
      (le_trans (by change _ + φ.req + _ + _ ≤ _; omega) q)
  all_goals exact at_tag _ (by norm_num) (G (by simp [Served]) h).1 (by have := (G (by simp [Served]) h).2; omega)
theorem tagged_le (h : w.size ≤ k) : (pair (num 0) w).size ≤ k + 8 := by simp only [Val.size, sizes]; omega
theorem ans_at [L : Lends E x φ] {z : Ora x.T} {s : Last x.T} {t u : Val} (h : oraCall θ φ z w) (g : lastAt a j s t) :
    Cost.Ex E δ (endPort θ φ) (pair (pair u w) t) (answerOf (T := x.T) x.U x.dl s.1.data z) exact (ansCode x) (oraFee θ ((bottomRates x).at φ) z) := by
  have := rowed E; have := Kem.lends_inner L 0
  have A := (ex_aside (δ := δ) ((ask_made x 13).spec E (Kem.inner φ 0) θ δ j (s.1.data.box x.T) z w t h g.data)).after
    (v := pair (pair u w) t) (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl
  have l : oraFee θ ((rates x 13).at (Kem.inner φ 0)) z + 100 ≤ oraFee θ ((bottomRates x).at φ) z := by
    simp only [oraFee, bottomRates, Rates.at, more_at, ← outer_zero]
    have : (rates x 13).bit₀ + (rates x 13).bit₁ * (Kem.inner φ 0).bit = 2 + 1 * φ.bit := by simp only [rates, Kem.inner]; omega
    rw [this]; split_ifs <;> omega
  have l' : oraFee θ φ z + 2 * (code (back θ z)).size + 100 ≤ oraFee θ ((bottomRates x).at φ) z := by
    simp only [oraFee, bottomRates, rates, Rates.at, more, Price.at, outer, pick3_eq, Nat.add_mul, one_mul]; split_ifs <;> omega
  obtain ⟨⟨rfl, b⟩, -, f⟩ := h
  rcases z with p | y | y | y
  · exact (Ex.pick (k := 0) (m := 5) (by cases p <;> rfl) rfl A).mono (fun _ _ => id) (by simp only [sizes]; omega)
  · exact (Ex.pick (k := 1) (m := 5) rfl rfl A).mono (fun _ _ => id) (by simp only [sizes]; omega)
  · exact (Ex.pick (k := 2) (m := 5) rfl rfl (ex_down (z := .s y) (y := (Ora.s y : Ora x.T)) (n := 3) 0 ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ ⟨_, rfl, ⟨⟨rfl,
      tagged_le b⟩, f, b⟩, by simp [Val.fst, Dealt.Call.isOra]⟩)).mono (fun _ _ => id) (by
        change _ + oraFee θ φ (.s y) + _ + _ ≤ _; simp only [sizes, back] at *; omega)
  · exact (Ex.pick (k := 3) (m := 5) rfl rfl (ex_down (z := .f y) (y := (Ora.f y : Ora x.T)) (n := 3) 0 ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ ⟨_, rfl, ⟨⟨rfl,
      tagged_le b⟩, b⟩, by simp [Val.fst, Dealt.Call.isOra]⟩)).mono (fun _ _ => id) (by
        change _ + oraFee θ φ (.f y) + _ + _ ≤ _; simp only [sizes, back] at *; omega)
theorem enter_made (x : Caps) : Made 300 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ (i : Dealt.Input x.G) w, dealtIn x i w →
    Cost.Ex E δ (endPort θ φ) w ((bottom x.T x.U x.dl).first i) (both any (lastAt (num 0) 0)) c 3000 := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ i w h => ?_, ?_⟩
  · have A (d : Cost.Held dig) : Ev E (pair w d.w) ((i.1, i.2.1).1, d.a, (i.1, i.2.1).2) (sized 192847)
        (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst))) 9 := by
      obtain ⟨_, _, rfl, _⟩ := d; obtain rfl := h; exact ⟨_, _, rfl, tight rfl, le_rfl⟩
    have D : Cost.Ex E δ (endPort θ φ) w (sample (unif Dig)) dig _ _ := Ex.mono inferInstance Sub.out le_rfl
    apply Ex.mono (hr := fun _ _ => id)
    · apply ex_map D; intro d
      exact (ev_unit (ev_fresh (x := x) (A d))).as fun _ => id
    · simp only [sizes, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem not_zero (z : Ora x.T) : num 0 ≠ code z := by rcases z with z | z | z | z <;> exact nofun
abbrev leaveCode : Code := onSome .fst (quote (code (([], [], [], []) : Dealt.Output))) .snd
theorem bottom_cert (x : Caps) : BottomCert x 250000 (bottomRates x) { a := 3000 } := by
  refine ⟨⟨(enter_made x).code, ansCode x, hostCode x, leaveCode⟩, ?_, fun E φ L δ _ N u hN hβ => ?_⟩
  · exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have C (θ a) {i : Cost.Rep Unit} {i' : Cost.Rep (Dealt.Input x.G)} (f : ∀ y w, i' y w → Cost.Ex E δ (endPort θ φ) w ((bottom x.T x.U x.dl).first y) (both i (lastAt a 0)) (enter_made x).code 3000) :=
    Kem.certTo (M := ⟨(enter_made x).code, ansCode x, hostCode x, leaveCode⟩) (o := Keygen.Op.isOra) (N := N) (e := 64) (u := u)
      (L := bottom x.T x.U x.dl) (U := opPort θ ((bottomRates x).at φ)) (J := endPort θ φ) (rα := maybe (strings φ)) (rα' := strings φ) (lastAt a) f
      (fun j _ z v s t o ⟨_, e, h, _⟩ g => by
        cases z <;> try cases o
        obtain rfl := Sum.inl.inj e
        obtain ⟨p, q, rfl⟩ : ∃ p q, v = pair p q := by
          rcases v with _ | ⟨p, q⟩; exacts [absurd h.2.1.1 (not_zero _), ⟨p, q, rfl⟩]
        exact ⟨_, rfl, ans_at h.2 g⟩)
      (fun j l z v s t o h g => host_at (l.trans hN) o h g) fun j _ o w s t h g => Ex.pure (h := (Ev.caseOption (·.getD ([], [], [], [])) (ev_fst h)
        ⟨_, _, run_quote .., ⟨⟨rfl, le_trans (by decide) (Nat.mul_le_mul_left 2 hβ)⟩, le_trans (by decide) hβ⟩, le_rfl⟩ fun z => ev_snd z.ok).le (by decide))
  simp only [Price.at, zero_mul, add_zero, add_comm u]
  refine ⟨fun j _ => lastAt (num 0) j, fun θ => C θ _ ((enter_made x).spec E φ θ δ), fun j _ s t _ g => g.data, fun θ a => ?_⟩
  have e : (fun (j _ : ℕ) (s : Last x.T) t => lastAt (num 0) j s t ∧ Since 258 a t.fst.snd.snd.snd.fst) = fun j _ => lastAt a j := by
    funext j k s; exact congrFun (congrFun (congrFun (since_iff a) j) k) s.1
  exact e ▸ C θ a fun _ _ h => h.elim
end Rime.Counted.KeyBox
