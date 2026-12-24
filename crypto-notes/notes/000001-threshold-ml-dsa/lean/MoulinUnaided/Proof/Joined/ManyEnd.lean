import MoulinUnaided.Proof.Joined.ManyTop
import MoulinUnaided.Proof.Joined.Quantum
/-! # The claims on many keys -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Tossed distM)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout names handed redrawn Engine.crs Engine.trapdoor
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}

def first (Q : Caps) (C : Finset ℕ) (κ : Fin G → Pair) : St Q :=
  (⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨.ofFn κ, 0⟩, fun _ => none), .init _)
theorem game_many (A : Adversary (many G Q) (Forgery τ)) : (capped _ Q).game C ((capped _ Q).unanswered 4) A =
    sample (each G fun _ => Stock.key) >>= fun κ => (A ((), fun i => if i ∈ C then some .init else none)).serve (capped _ Q).answer
      ((first Q C κ).up G) >>= fun r => (capped _ Q).unanswered 4 r.1 r.2 := by
  generalize (capped (many G Q) Q).unanswered 4 = win
  rw [Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, St.up, first, up, List.map_map]
  congr! 5
theorem translates (hN : NoName) : Translates := fun G Q Z C R B => by
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  have h1 := simulate (G := G) hN (B i) (fun _ _ => False) [] .empty (.start C Q 0) (first Q C) (fun _ => Stock.key)
    (fun κ => ⟨fun σ => ⟨rfl, fun i => by simp [St.cfg, first, Log.Corrupt], ⟨rfl, rfl, fun _ => rfl, rfl, rfl, nofun, rfl, nofun⟩,
      fun _ _ => ⟨rfl, fun _ _ _ => rfl, nofun, nofun⟩, fun _ _ _ => id⟩, rfl, fun _ _ => rfl⟩) ⟨rfl, rfl⟩ fun _ _ => rfl
  have h2 : ((capped _ Q).game C ((capped _ Q).unanswered 4) (translate G B)).Same (sample (each G fun _ => Stock.key) >>= fun κ =>
      (B i).serve (both G Q Z C R) ((fun _ _ => False, [], .empty), first Q C κ) >>= fun r => verdict r.1 r.2.2.1) := by
    rw [game_many]
    refine Prog.Same.right _ fun κ => (play_up (C := C) hN _ _ ⟨fun _ => rfl, fun i => by simp [first, Log.Corrupt]⟩).trans
      ((lazy_eager hN verdict _ _ [] nofun fun _ _ => ⟨rfl, rfl⟩).trans ?_)
    rw [show fillSt C [] (first Q C κ) = .pure (first Q C κ) from (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)]
    refine .trans (Prog.Same.sample_pure ..) (.of_eq ?_)
    simp only [serve_map, serve_serve_pair, bind_map_left]; rfl
  have h3 := (h1.trans (.of_eq (by simp only [_root_.map_bind]))).trans (h2.map (decide ·)).symm
  rw [Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, forgeryMany, Model.adv, pr_decide]
  exact le_of_eq (congrArg (fun μ : PMF Bool => (μ true).toReal) (h3.lazy_eq Oracle.law fun _ => none))
theorem admit_coins (sid t L p) (w : (after Q Z C R).σ) (c) :
    admit G Q Z C R sid t L p (w.1, c) = (fun o => (o.1, o.2.1, c)) <$> admit G Q Z C R sid t L p w := by
  simp only [admit]; split_ifs
  exacts [rfl, rfl]
theorem ruled (hG : Gives) (ok : Z.Ok C) : (later G Q Z C R).IdealRules layout := by
  let K := rest Q Z C R
  have st {β : Type} (p : Prog Oracle Oracle.Answer (β × K.St)) (T) : distM 0 ((later G Q Z C R).step p T) = K.law p T := K.law_step layout p T
  have one (x z T) : distM 0 ((Coin.Prog.ask x .ret).serve (later G Q Z C R).upper.answer (z, T)) = K.law ((later G Q Z C R).answer x z) T :=
    (congrArg _ (bind_pure ((later G Q Z C R).upper.answer x (z, T)))).trans (st _ _)
  refine ⟨(·.2), fun w c => (w.1, c), fun _ _ => True, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (admit_coins _ _ _ _ w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => absurd trivial h, fun _ r hr => ?_⟩,
    fun ρ v w => (one (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin layout w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (one (.inr (some v, .final a u out)) w.1 w.2).trans ?_,
    fun v a u out w h => absurd trivial h, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => rfl⟩
  · rintro (x | x) w c h
    · exact (st _ _).trans ((K.law_coins (K.outer_coins layout w.1 x c) _).trans (congrArg _ (st _ _)).symm)
    · exact absurd h (by simp)
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (st _ _ ▸ hr)
    simp only [later, admit] at hy
    split_ifs at hy
    · obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hf; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
  · have hc : Engine.Consistent layout w.1.2 a u out := ⟨h1, h2, h3, h4, h5, h6⟩
    have law : redrawn v a u out = (given Engine.prior (a.Agrees u)).bind fun u' => handed v (Engine.honestPart (a.entry u' out)) := by
      unfold redrawn; exact (hG Z C R v _ a u out 0 ok hc).symm
    have e (u') : distM 0 ((later G Q Z C R).upper.enter v (a.entry u' out) w) = K.law (admit G Q Z C R v.sid (taskOf v.key a.t)
        (Live a.t (Layout.unlisted out.told)) (handed v (Engine.honestPart (a.entry u' out))) w.1) w.2 := st _ _
    rw [show (later G Q Z C R).answer (.inr (some v, .final a u out)) w.1 = admit G Q Z C R v.sid (taskOf v.key a.t)
      (Live a.t (Layout.unlisted out.told)) (redrawn v a u out) w.1 from if_pos hc, law]
    simp only [e, admit]
    split_ifs
    · show (PMF.bind (PMF.bind _ _) _).map _ = _
      rw [PMF.bind_bind, PMF.map_bind]; rfl
    · exact (PMF.bind_const ..).symm
  · show (later G Q Z C R).step (admit G Q Z C R _ _ _ _ w.1) w.2 = (later G Q Z C R).step (admit G Q Z C R _ _ _ _ w.1) w.2
    rw [Engine.honestPart_congr h1 h2 h3 h4, h1, h2]
theorem total_mono {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total G n A x ≤ total G n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
theorem toMany' (hG : Gives) (hT : Translates) (ok : Z.Ok C) (A : Attacker Q Z C R) :
    forgery G n A ≤ total G n A (forgeryMany G Q C (reduce G n A)) :=
  (Engine.realizes _ _ _ (later G Q Z C R) (rules n) A (setup_ok ok) (rules_ok n) (ruled hG ok)).trans (total_mono (hT G Q Z C R _))
theorem toScheme (hG : Gives) (hT : Translates) (hM : ManyKeys) : ToScheme := fun G Q _ C _ _ A ok =>
  (toMany' hG hT ok A).trans (total_mono (hM G Q C _))
theorem later_one : later 1 Q Z C R = drawn Q Z C R := by
  have nm (b : Prep) (sid t) : name 1 Q C b sid t = b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ := by cases t <;> rfl
  have tk (b : Prep) (sid t) : Takes 1 Q C b sid t = Joined.Takes Q C b sid t := by rw [Takes, nm]; rfl
  refine congrArg₂ (fun h e => ({ after Q Z C R with answer := h, enter := e } : Engine.After (rest Q Z C R).face (Forgery τ))) ?_ ?_
  · funext x w
    rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | rfl | skip
    simp only [Engine.Draw.functionality, draw, admit, nm, tk, true_and]
    by_cases hc : Engine.Consistent layout w.2 a u out
    swap
    · erw [if_neg hc, if_neg hc]; rfl
    erw [if_pos hc, if_pos hc]
    by_cases h : Joined.Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key a.t)
    · erw [if_pos h, if_pos h]; rfl
    · erw [if_neg h, if_neg h]; rfl
  · funext v e w
    refine Eq.trans ?_ (if_pos trivial).symm
    simp only [admit, nm, tk]
    show _ = _ <$> ite (Joined.Takes Q C w.1.1.shared.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs <;> rfl
theorem oneKey (hG : Gives) : OneKey := fun Q Z C R n A ok => by
  rw [forgery, later_one]; exact real_eq (after Q Z C R) _ (drawn_same hG ok) ..
theorem translator_calls {c : Move (scheme Q) → Bool} {d : (rest Q Z C R).Call → Bool} (h1 : ∀ x, d (.inl x) = c x)
    (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat) (x w) :
    Law.Calls c (translator G Q Z C R x w) (d x).toNat := by
  rcases x with x | ⟨_ | v, _ | _⟩
  · rw [h1]
    have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
    cases x <;> simp only [translator, Joined.translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
  · simp only [translator, Joined.translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translator]; split_ifs; exacts [⟨h2 .., fun _ => trivial⟩, trivial, trivial]
theorem reduce_calls {c : Move (scheme Q) → Bool} {c' : Move (many G Q) → Bool} {d : (rest Q Z C R).Call → Bool}
    {o : Engine.Move (rest Q Z C R).face → Bool} (h0 : ∀ x, Law.Calls c' (toMany x) (c x).toNat) (h1 : ∀ x, d (.inl x) = c x)
    (h2 : ∀ y sid t N, (c (.ideal none (.inl (.name sid t N)))).toNat ≤ (d (.inr y)).toNat)
    (h3 : ∀ x, d (.inl x) = o (.base (.inl x))) (h4 : ∀ x y, (∀ z, x ≠ .base (.inl z)) → (d (.inr y)).toNat ≤ (o x).toNat)
    {A : Attacker Q Z C R} {k} (hA : ∀ i, Law.Calls o (A i) k) (n i) : Law.Calls c' (reduce G n A i) k := by
  let e : Engine.Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce translate Layer.run aside
  refine via_calls h0 (Law.calls_map.2 (serve_calls (c := d) (translator_calls h1 h2)
    (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _))
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x t => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    by_cases hx : ∃ z, x = .base (.inl z)
    · obtain ⟨z, rfl⟩ := hx
      simp only [Engine.answer]
      exact .ite (.map _ (.call (h3 z ▸ le_rfl))) trivial
    · have := fun y => h4 x y fun z e => hx ⟨z, e⟩
      refine cnt_answer (F := (rest Q Z C R).face) (e := e) (fun _ _ => rfl) (fun v y => ?_) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
      · exact ⟨this (v, y), fun _ => trivial⟩
      rcases y with z | y
      exacts [absurd ⟨z, e⟩ hx, this y]
theorem reduce_sends {A : Attacker Q Z C R} {M} (h : Sends (isOracle Q) A M) : Sends Move.isOracle (reduce G n A) M :=
  reduce_calls (c := (!Move.isOracle ·)) (d := Sum.elim (!Move.isOracle ·) fun _ => true) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun x => by cases x <;> rfl)
    (fun x _ h => by rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (h z) | exact le_rfl) h n
attribute [local irreducible] reduce Law.Calls in
theorem secure (hG : Gives) (hT : Translates) (hM : ManySecure) : Secure := fun G Q Z C R n A α k M ok h1 h2 h3 h4 le => by
  have s := hM G Q C (reduce G n A) α k M h1 h2 (reduce_calls (c := Move.isOracle) (d := Sum.elim Move.isOracle fun _ => false)
    (fun x => by unfold Law.Calls; cases x <;> exact ⟨le_rfl, fun _ => by unfold Law.Calls; trivial⟩) (fun _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun x => by cases x <;> rfl) (fun _ _ _ => Nat.zero_le _) h3 n) (reduce_sends h4) le
  exact ⟨(toMany' hG hT ok A).trans (total_mono s.1), (toMany' hG hT ok A).trans (total_mono s.2)⟩
end MoulinUnaided.Joined.Many
