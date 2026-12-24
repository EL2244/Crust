import WiderHalves.Gate.Proof.Backed
/-! # The gate: the two bounds -/
noncomputable section
namespace WiderHalves.Gate
open Classical Finset Function Common
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {P : Signer V} {G : Approvers} (ν : (z : Z) → PMF (V z))
  (goal : P.Goal α) (A : Adversary P G α)

/-- The gated game up to its verdict. -/
def trace : Tagged (Link P G) (Ora.Ans P G) ((Set P.Session → Prop) × Log P G × P.Config) := do
  let (pub, s) ← up P.setup; let ((o, w), g) ← (front A pub).serve servers (P.first s)
  (·, w, g) <$> up (goal pub o g.state g.fallen)
theorem play_eq : play goal A = (fun r => r.1 r.2.1.backed) <$> trace goal A := by
  simp only [play, trace, map_bind, Functor.map_map]
/-- The true answers to tags. -/
def truly (k : Link P G → Key) : (x : Ora P G ⊕ Tagging (Link P G)) → Prog (Ora P G) (Ora.Ans P G) (Two (Ora.Ans P G) Tagging.Ans x)
  | .inl z => call z | .inr y => pure (y.real G.F k)
theorem truly_book (k) (p : Tagged (Link P G) (Ora.Ans P G) β) (b) : p.via (truly k) = Prod.fst <$> p.serve (trueHost G.F k) b := by
  rw [← keyed_book]; congr 1; funext x; cases x <;> rfl
theorem unif_congr (i j : Fintype β) [Nonempty β] : @unif β i _ = @unif β j _ := by rw [Subsingleton.elim i j]
theorem chance_eq : chance ν goal A = (mean (unif (Link P G → Key)) fun k => odds (laws P G ν) ((play goal A).via (truly k))).toReal := by
  rw [chance, world_eq, pr_random, keyed, odds_sample]
  refine congrArg ENNReal.toReal (congrArg₂ mean (unif_congr ..) (funext fun k => congrArg (odds _) (congrArg ((play goal A).via ·) (funext fun x => ?_))))
  cases x <;> rfl
theorem up_truly (k) (p : Code V β) : (up p).via (truly (G := G) (P := P) k) = p.via fun z => call (R := Ora.Ans P G) (Sum.inl z) := by
  rw [up, via_via]; rfl

theorem serve_swap {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ × τ → Prog Q' R' (R x × σ × τ)}
    {h' : (x : Q) → τ × σ → Prog Q' R' (R x × τ × σ)} (e : ∀ x s t, (fun r => (r.1, r.2.swap)) <$> h' x (t, s) = h x (s, t))
    (p : Prog Q R α) (s : σ) (t : τ) (f : α × σ × τ → Prog Q' R' β) :
    p.serve h (s, t) >>= f = p.serve h' (t, s) >>= fun a => f (a.1, a.2.swap) := by
  rw [← bind_map_left (fun a : α × τ × σ => (a.1, a.2.swap)), serve_abs Prod.swap (h' := h) fun x u => e x u.2 u.1]; rfl
/-- The reduction plays the same game, and its verdict reads the approved sessions. -/
theorem reduction_eq : P.chance ν goal (reduction A) = (mean (unif (Link P G → Key)) fun k => odds (laws P G ν)
    (((fun r => r.1 {x | x ∈ r.2.2.approved}) <$> trace goal A).via (truly k))).toReal := by
  rw [Signer.chance, pr_random]
  refine congrArg _ ?_
  simp only [← odds_aside]
  rw [← odds_sample]
  refine odds_same _ (.symm (.trans (.right _ fun k => .of_eq ?_) (.trans (.sample_comm _ P.setup fun k y =>
    (front A y.1).serve (fun x (u : P.Config × Tab fun _ : Point P G => Dig) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((servers x u.1).via (truly k)).serve (keeps fun _ => unif Dig) u.2) (P.first y.2, fun _ => none) >>= fun r =>
        (· {x | x ∈ r.2.1.approved}) <$> goal y.1 r.1.1 r.2.1.state r.2.1.fallen) (.right _ fun y => .of_eq ?_))))
  · simp only [aside, trace, map_bind, Functor.map_map, via_bind, via_map, up_truly, serve_seq, serve_map, keeps_left,
      bind_map_left, via_serve, serve_serve_pair]
  · simp only [reduction, aside, serve_seq, serve_map, serve_sample, map_bind, bind_map_left, bind_assoc, Functor.map_map,
      serve_via, serve_serve_pair]
    refine congrArg _ (funext fun k => ?_)
    refine serve_swap ?_ _ _ _ _
    rintro (c | p | t) g T
    · rw [← serve_via, servers, up_truly, keeps_left]; simp [keeps]
    · simp only [servers, truly, serve_map, serve_call, keeps]
      cases T p <;> simp
    · simp [servers, truly]

theorem post_trace (h : goal.Antitone) (k) : Post (ro (laws P G ν)) ((trace goal A).serve (trueHost G.F k) ⟨[], [], []⟩) (fun _ => none)
    fun r T => Antitone r.1.1 ∧ ∃ pk, Inv pk r.1.2.1 (r.1.2.2, r.2, T) := by
  refine .serve ((low_up ν k _ (leaves_true _) _ _).bind fun y u ⟨_, a, _⟩ => Post.bind (P := fun r t => Inv (P.pk y.1) r.1.2 (r.2, t))
    (.serve ?_) fun r t i => .map ((low_up ν k _ (h ..) t.1 t.2).mono fun _ t' ⟨b, c, d⟩ =>
      ⟨b, _, (Le.table (s := (r.2, t)) (s' := (r.2, t')) rfl c d).2.2 i⟩))
  obtain ⟨b, T⟩ := u
  obtain rfl : b = _ := a
  exact post_front ν k A y.1 y.2 T
theorem calls_true {n : ℕ} (k) {p : Tagged (Link P G) (Ora.Ans P G) β} (hp : Law.Calls Sum.isLeft p n) (b) :
    Law.Calls (fun _ => true) (p.serve (trueHost G.F k) b) n := by
  refine law_mono (law_serve (k := 1) (fun x b => ?_) hp b) (by simp)
  rcases x with z | ⟨e, u⟩ | ⟨e, u, t⟩ | e
  exacts [.map (.call_one _), trivial, trivial, trivial]
/-- A win is a win against Π, or a false tag passed, or two digests are equal. -/
theorem split (h : goal.Antitone) {qH : ℕ} (hH : Law.Calls Sum.isLeft (play goal A) qH) : chance ν goal A ≤ P.chance ν goal (reduction A) +
    (forged (laws P G ν) G.F (fun b => ∃ e ∉ known P G, e ∈ b.forged) (play goal A)).toReal + qH ^ 2 / 2 ^ 513 := by
  have fin (f : (Link P G → Key) → Prog (Ora P G) (Ora.Ans P G) Prop) : mean (unif _) (fun k => odds (laws P G ν) (f k)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_ind_le_one ..
  rw [chance_eq, reduction_eq, forged, unif_congr (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) ..) inferInstance,
    ← ENNReal.toReal_add (fin _) (fin _)]
  refine toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) (by positivity) ?_
  rw [← mean_add, ← mean_add_const]
  refine mean_mono _ fun k _ => ?_
  rw [play_eq] at hH ⊢
  refine le_trans ?_ (add_le_add le_rfl (birthday_real (laws P G ν) mark (mark_rare ν) _ (calls_true k (law_map.1 hH) ⟨[], [], []⟩)))
  simp only [truly_book k _ ⟨[], [], []⟩, odds, serve_map, mean_lawWith_map, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨a, pk, i⟩ := post_trace ν goal A h k r hr
  refine (ind_mono fun w => ?_).trans ((ind_or_le ..).trans (add_le_add (ind_or_le ..) le_rfl))
  by_cases s : Sep mark r.2
  · by_cases f : ∃ e ∉ known P G, e ∈ r.1.2.forged
    exacts [.inl (.inr f), .inl (.inl (a (i.backed s f) w))]
  · exact .inr s

/-! ## With static corruption no key outside the known links is shown -/
theorem quiet_up {c : Ora P G ⊕ Tagging (Link P G) → Bool} (hc : ∀ z, c (.inl z) = false) (p : Code V β) : (up p).Calls c 0 :=
  (Prog.Calls.via (k := 0) (fun z => .call_zero (hc _) _) (.none p 0)).mono (by simp)
/-- Marks a call of the gate's code that shows a key outside the known links. -/
def outside : Ask P G → Bool | .tags (.shown e) => e ∉ known P G | _ => false
theorem static_shows (h : ¬ P.adaptive) (h' : ¬ G.late) : Law.Calls (showsOutside (known P G)) (play goal A) 0 := by
  have z {γ : Type} {p : Acts P G γ} (hp : p.Calls outside 0) (g) : (p.serve servers g).Calls (showsOutside (known P G)) 0 := by
    refine (Prog.Calls.serve (k := 1) (fun x g => ?_) hp g).mono (by simp)
    rcases x with c | p | (⟨e, u⟩ | ⟨e, u, t⟩ | e)
    exacts [quiet_up (fun _ => rfl) _, .map (.call_zero rfl _), .map (.call_zero rfl _), .map (.call_zero rfl _),
      .map ((Prog.Calls.call _).mono (by simp [showsOutside, outside]))]
  have mu (pk x) : (muOf (P := P) (G := G) pk x).Calls outside 0 := (Prog.Calls.digest (k := 0) (fun _ => .call_zero rfl _) ..)
  have e0 {γ n} {f : Fin n → Acts P G γ} (hf : ∀ i, (f i).Calls outside 0) : (each n f).Calls outside 0 := (Prog.Calls.each hf).mono (by simp)
  refine (Prog.Calls.bind_le (a := 0) (b := 0) (quiet_up (fun _ => rfl) _) (fun y => .bind_le (a := 0) (b := 0) ?_
    (fun _ => .map (quiet_up (fun _ => rfl) _)) le_rfl) le_rfl).law
  rw [front, serve_seq]
  refine .bind_le (a := 0) (b := 0) (z (e0 fun a => e0 fun i => ?_) _) (fun r => ?_) le_rfl
  · split_ifs with c
    exacts [.map (.call_zero (by simpa [outside] using c) _), .pure _ _]
  rw [serve_serve_pair]
  refine .map ((Prog.Calls.serve (k := 0) (fun x u => .map ?_) (.none _ 0) _).mono (by simp))
  rcases x with (z' | p) | x | ⟨i, x, sid⟩ | ⟨a, r, S, t⟩ | a | i
  · exact z (.map (.call_zero rfl _)) _
  · exact z (.map (.call_zero rfl _)) _
  · exact z (.map (.call_zero rfl _)) _
  · exact z (.bind_le (a := 0) (b := 0) (mu ..) (fun m => .map (e0 fun a => .bind_le (a := 0) (b := 0)
      (.map (.call_zero (x := Ask.hash (m, sid, a, i)) rfl _)) (fun u => .call_zero (x := Ask.tags (.give (a, i) u)) rfl _) le_rfl)) le_rfl) _
  · refine z (.bind_le (a := 0) (b := 0) (.call_zero (x := Ask.signer (.ask a r)) rfl _) (fun y => .bind_le (a := 0) (b := 0) ?_ (fun v => .map (.call_zero (x := Ask.signer (.decide _)) rfl _)) le_rfl) le_rfl) _
    cases y with
    | none => exact .pure _ _
    | some y => exact .ite (.bind_le (a := 0) (b := 0) (mu ..) (fun _ => e0 fun _ => .ite (.bind_le (a := 0) (b := 0)
        (.map (.call_zero rfl _)) (fun _ => .call_zero rfl _) le_rfl) (.pure _ _)) le_rfl) (.pure _ _)
  · rw [answer, serve_seq, serve_call, servers, Signer.answer, if_neg fun c => h c.1]
    exact .pure _ _
  · rw [answer, if_neg h']; exact .pure _ _

theorem static : Static := fun _ _ _ ν P G goal A qH qT h hH hT s s' => by
  have a := split ν goal A h hH
  have b := static_tags (laws P G ν) G.F (static_shows goal A s s') hT
  rw [world_eq]
  have e : (known P G)ᶜ = @compl _ (@BooleanAlgebra.toCompl _ (@Finset.booleanAlgebra _ _ fun a b => propDecidable (a = b))) (known P G) := by
    ext; simp
  rw [e]; linarith
theorem adaptive : Adaptive := fun _ _ _ ν P G goal A qH qT h hH hT => by
  have a := split ν goal A h hH
  have b := adaptive_tags (laws P G ν) G.F (known P G) _ hT
  dsimp only; rw [world_eq]
  have e : (known P G)ᶜ = @compl _ (@BooleanAlgebra.toCompl _ (@Finset.booleanAlgebra _ _ fun a b => propDecidable (a = b))) (known P G) := by
    ext; simp
  rw [e]; linarith
end WiderHalves.Gate
