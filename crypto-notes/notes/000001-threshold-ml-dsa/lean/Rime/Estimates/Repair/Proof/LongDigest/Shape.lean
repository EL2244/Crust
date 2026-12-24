import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTop
import Rime.Estimates.Repair.Proof.LongDigest.Sort
open Common Common.Hop Rime.Estimates.Repair.Still.Keygen.Shape
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shape
section
variable {I Q α I' Q' α' Z Γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem spends_more {c : Q → Bool} {p : Prog Q R α} {n n' : ℕ} {P : α → Prop} (h : Law.Spends c p n fun a _ => P a) (l : n ≤ n') :
    Law.Spends c p n' fun a _ => P a := by
  induction p generalizing n n' with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem steps_more {L : Layer I R α I' R' α'} {o c Inv} {n n' : ℕ} (h : L.Steps o c Inv n) (l : n ≤ n') : L.Steps o c Inv n' :=
  ⟨fun i => spends_more (h.first i) l, fun x s a b => spends_more (h.host x s a b) l, fun a s b => Law.calls_mono (h.last a s b) l⟩
theorem weigh_ends [AddCommGroup Γ] {o : Q → Bool} {enc} {e : α → Γ} {k n : ℕ} {p : Prog (Q ⊕ Z) (Two R V) α}
    (h : Hop.Ends (onSide fun _ => true) enc (e <$> p) n) : Weigh o k p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h
  | ask y f ih =>
    rcases y with x | z
    · exact absurd h.1 Bool.false_ne_true
    have := h.2
    split_ifs at this with c
    · obtain ⟨b, hb⟩ := this
      exact ⟨c.ge, fun r => ih r (show Hop.Ends _ enc (e <$> f r) _ from (show e <$> f r = _ from hb r) ▸ trivial)⟩
    · exact ⟨this.1.le, fun r => ih r (this.2 r)⟩
end
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {α : Type}

theorem serve_look (p : Look T α) (t : Last T) :
    (look p).serve ((Keygen.bottom T C' ld).inner Spot.Ans) t = (·, t) <$> p.via (thru ld t.1.data) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih =>
    rcases y with z | z
    · show (right ((·, t) <$> answerOf ld t.1.data z) >>= fun r => (look (k r.1)).serve _ r.2) = _ <$> (right (answerOf ld t.1.data z) >>= _)
      simp only [Common.right_map, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext ih)
    · exact congrArg (Prog.ask (Sum.inr (Sum.inl z))) (funext ih)
theorem bottom_pub (z : Ora T) (t : (Dig × Opened G) × Last T) :
    (bottom T C' ld).host (.pub z) t = (·, t) <$> (reads t.1.2 z).via (thru ld t.2.1.data) := by
  show _ <$> (look (reads t.1.2 z) >>= fun a => pure (a, t.1)).serve _ t.2 = _
  erw [Law.serve_bind, serve_look]
  exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
theorem weigh_reads (d : Opened G × Data G) (z : Ora T) (k : ℕ) :
    Weigh Dealt.Call.isOra k ((reads d.1 z).via (thru ld d.2)) (max k 2) := by
  cases z
  case s x => exact weigh_below rfl (le_max_left ..)
  case f y => exact weigh_below rfl (le_max_left ..)
  case h x =>
    exact weigh_mono (weigh_ends (ends_reads (Γ := ℤ) (enc' := fun _ _ => 0) (code := fun _ _ => 0) (fun _ _ => ⟨0, fun _ => rfl⟩) ld d x))
      (le_max_right ..)
  case a rho =>
    refine weigh_bind (m := 0) (weigh_right (weigh_mono (weigh_plain (n := 1) ?_) (one_le_two.trans (le_max_right k 2)))) fun _ => trivial
    rw [ask]; split_ifs
    exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
theorem below_profile : (bottom T C' ld).Profile Op.isOra Dealt.Call.isOra (max · 2) := fun x s h => by
  cases x
  case pub z => exact ⟨_, bottom_pub z s, weigh_reads (s.1.2, s.2.1.data) z⟩
  all_goals cases h

theorem calls_look {c : Op T ⊕ Spot G → Bool} {p : Look T α} {n : ℕ}
    (h : Law.Calls (Sum.elim (fun z => c (.inl (.pub z))) fun z => c (.inr z)) p n) : Law.Calls c (look p) n := by
  simpa only [one_mul, look] using calls_via (c' := c) (k := 1) h fun | .inl _ | .inr _ => calls_call _ (one_mul _).ge
theorem openings_calls {c : Ora T ⊕ Spot G → Bool} {n : ℕ} (h : ∀ z, (c (.inr z)).toNat ≤ n) (cs ds) :
    Law.Calls c (openings cs ds) (G.n * n) := calls_each fun _ => calls_ite trivial (Keygen.Shape.calls_map (calls_call _ (h _)))
theorem relist_calls {c : Ora T ⊕ Spot G → Bool} {n : ℕ} (h : ∀ x, (c (.inl (.h x))).toNat ≤ n) (p e) :
    Law.Calls c (relist p e) (G.n * n) := calls_each fun _ => calls_ite trivial (calls_call _ (h _))
theorem toss_calls {c : Op T ⊕ Spot G → Bool} {a b m : ℕ} (ha : ∀ z, (c (.inr z)).toNat ≤ a) (hb : ∀ x, (c (.inl (.pub (.h x)))).toNat ≤ b)
    (V cs ds) (hm : ∀ ds, (c (.inl (.toss V cs ds))).toNat ≤ m) (s) : Law.Calls c (host (.toss V cs ds) s) (G.n * a + (G.n * b + (m + b))) :=
  calls_add (calls_look (openings_calls ha ..)) fun _ => calls_add (calls_look (relist_calls hb ..)) fun _ =>
    calls_add (calls_call _ (hm _)) fun | some _ => Keygen.Shape.calls_map (calls_look (calls_call _ (hb _))) | none => trivial
theorem host_calls (a : Op T → Bool) (ha : ∀ x, a (.pub (.h x)) = false) (ht : ∀ V cs ds ds', a (.toss V cs ds) = a (.toss V cs ds'))
    (y : Op T) (s) : Law.Calls (onBelow a) (host y s) (a y).toNat := by
  cases y
  case pub z =>
    refine Keygen.Shape.calls_map (calls_look ?_)
    cases z
    case h x =>
      have o (x) : Law.Calls (Sum.elim (fun z => a (.pub z)) fun _ => false) (ora (T := T) (.h x)) (a (.pub (.h x))).toNat := calls_call _ le_rfl
      cases x
      case coin =>
        rw [reads]; split
        exacts [o _, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩]
      case rho =>
        rcases s.2 with _ | ⟨p, r⟩ <;> rw [reads]
        · exact calls_call _ (Nat.zero_le _)
        · split_ifs
          exacts [calls_call _ (Nat.zero_le _), trivial, calls_call _ (Nat.zero_le _)]
      all_goals exact o _
    all_goals exact calls_call _ le_rfl
  case toss V cs ds =>
    simpa using toss_calls (c := onBelow a) (a := 0) (b := 0) (fun _ => le_rfl) (fun x => by simp [ha]) V cs ds
      (fun ds' => (congrArg Bool.toNat (ht V cs ds' ds)).le) s
  all_goals exact Keygen.Shape.calls_map (calls_call _ le_rfl)
theorem digest_steps {c : Op T ⊕ Spot G → Bool} {n : ℕ} (h : ∀ x s, ¬ x.isOra → Law.Calls c (host x s) n) :
    (digest T).Steps Op.isOra c (fun _ => True) n :=
  ⟨fun _ => trivial, fun x s e _ => spends_of (h x s e) (leaves_true _), fun _ _ _ => trivial⟩
theorem below_steps (tl : Tools) (fit : Fit T C' ld w) : (bottom T C' ld).Steps Op.isOra (Sum.elim Dealt.Call.isOra fun _ => true)
    (fun s => True ∧ Capped ld s.2.1) (3 * work G w) := by
  have a : (digest T).Steps Op.isOra (Sum.elim Op.isOra fun _ => true) (fun _ => True) (2 * G.n + 1) := digest_steps fun x s e => by
    cases x
    case pub => exact absurd rfl e
    case toss V cs ds =>
      exact Law.calls_mono (toss_calls (a := 1) (b := 1) (m := 0) (fun _ => le_rfl) (fun _ => le_rfl) V cs ds (fun _ => le_rfl) s) (by omega)
    all_goals exact Keygen.Shape.calls_map (calls_call _ (Nat.zero_le _))
  have b : (digest T).Steps Op.isOra (onBelow (!Op.isOra ·)) (fun _ => True) 1 := digest_steps fun x s _ =>
    Law.calls_mono (host_calls _ (fun _ => rfl) (fun _ _ _ _ => rfl) x s) (Bool.toNat_le _)
  refine steps_more (tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (digest T) (Keygen.bottom T C' ld) _ _ _ _ _ _ _ _ _ bottom_profile a b (bottom_steps fit)) ?_
  have l : width G ≤ G.n + 2 := max_le (by omega) (by have := G.W.C.card_le_univ; rw [Fintype.card_fin] at this; omega)
  have m : max 1 (max 1 (width G)) ≤ G.n + 2 := by omega
  have := Nat.mul_le_mul_left (2 * G.n + 1) m
  have : (2 * G.n + 1) * (G.n + 2) ≤ work G w := by
    unfold work Setting.width
    nlinarith [Nat.zero_le (pieceSets G).length, Nat.zero_le w, Nat.zero_le ((2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1) + w))]
  omega
theorem reach_steps (r : ℕ) (a : Op T → Bool) (c : Dealt.Call T → Bool) (n : ℕ) (l : 1 ≤ n) (re : ∀ x, a x → reaches x)
    (ha : ∀ x, a (.pub (.h x)) = false) (ht : ∀ V cs ds, a (.toss V cs ds) = false)
    (up : ∀ x s, ¬ x.isOra → Law.Calls a (serve C' ld r x s) n) (low : ∀ x s, Law.Calls (onBelow c) (finish C' ld x s) (a x).toNat) :
    (toDealt T C' ld r).Steps Call.isOra (onBelow c) (fun s => True ∧ True ∧ Capped ld s.2.2.1) n := by
  have e := upper_ends (T := T) (C' := C') (ld := ld) r
  have less {γ : Type} {p : Prog (Op T ⊕ Empty) (Two Op.Reply Nothing) γ} (u : Law.Calls (onBelow reaches) p 1) : Law.Calls (onBelow a) p n :=
    Law.calls_mono (calls_less u fun | .inl x => re x | .inr z => z.elim) l
  have u : ∀ (y : Op T ⊕ Spot G) (t : Last T), Law.Calls (onBelow c) ((Keygen.bottom T C' ld).inner Spot.Ans y t) (onBelow a y).toNat := fun
    | .inl y, t => calls_right (low y t)
    | .inr z, t => ⟨le_rfl, fun _ => trivial⟩
  have v : ∀ (y : Op T ⊕ Spot G) (t : Last T), Capped ld t.1 → Leaves (Capped ld ·.2.1) ((Keygen.bottom T C' ld).inner Spot.Ans y t) := fun
    | .inl y, t, h => leaves_right (finish_capped y t h)
    | .inr z, t, h => fun _ => h
  exact comp_steps (upper C' ld T r) (bottom T C' ld) _ a c (fun t => True ∧ Capped ld t.2.1) n (fun i => less (e.1 i))
    (fun x s h => calls_alone (up x s h)) (fun b s => less (e.2 b s))
    (fun i => ⟨calls_add (n := 0) (m := 0) (calls_right (Keygen.Shape.calls_map (calls_sample _))) fun _ => trivial,
      leaves_bind (leaves_right (first_capped i)) fun _ h => ⟨trivial, h⟩⟩)
    (fun y t => Keygen.Shape.calls_map (calls_serve u (host_calls a ha (fun _ _ _ _ => by rw [ht, ht]) y t.1) t.2))
    (fun y t h => leaves_bind (leaves_serve (P := fun t : Last T => Capped ld t.1) v _ h.2) fun _ e => ⟨trivial, e⟩) fun _ _ => trivial
theorem light (r : ℕ) (x : Call T) (s : Up T × (Dig × Opened G) × Last T) (h : x matches .spare .. | .name _ | .start _ | .away ..) :
    Law.Calls (onBelow fun _ : Dealt.Call T => true) ((toDealt T C' ld r).host x s) 0 := by
  have fb : ∀ (y : Op T ⊕ Spot G) (t : Last T), Law.Calls (onBelow fun _ : Dealt.Call T => true)
      ((Keygen.bottom T C' ld).inner Spot.Ans y t) (onBelow reaches y).toNat := fun
    | .inl y, t => calls_right (finish_below _ reaches (fun _ => le_rfl) (fun _ => le_rfl) (fun x y _ e => by simp [reaches, e]) y t)
    | .inr z, t => ⟨le_rfl, fun _ => trivial⟩
  have u : ∀ y t, Law.Calls (onBelow fun _ : Dealt.Call T => true) ((bottom T C' ld).inner (upper C' ld T r).V y t)
      (onBelow reaches y).toNat := fun
    | .inl y, t => calls_right (Keygen.Shape.calls_map (calls_serve fb (host_calls reaches (fun _ => rfl) (fun _ _ _ _ => rfl) y t.1) t.2))
    | .inr z, t => ⟨le_rfl, fun _ => trivial⟩
  exact Keygen.Shape.calls_map (calls_serve u (calls_alone (light_serve r x s.1 h)) s.2)
theorem profiled (tl : Tools) : Profiled := fun G T C' ld w r fit => by
  refine ⟨⟨fun s x h => ?_, fun t x k h => ?_⟩, fun s => True ∧ True ∧ Capped ld s.2.2.1, fun s h => h.2.2.fits, ?_, ?_, ?_⟩
  · cases x
    case ora z =>
      show _ <$> (right ((bottom T C' ld).host (.pub z) s.2) >>= fun x => pure ((x.1, s.1), x.2)) = _
      erw [bottom_pub, Common.right_map]
      exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
    all_goals cases h
  · cases x
    case ora z => exact weigh_right (weigh_reads t z k)
    all_goals cases h
  · have c := (counts G T C' ld w r fit).2
    refine steps_more (tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (upper C' ld T r) (bottom T C' ld) _ _ _ _ _ _ _ _ _ below_profile (steps_less c _)
      (steps_less c _) (below_steps tl fit)) ?_
    show work G w * 2 + _ ≤ _
    nlinarith
  · exact reach_steps r forwards _ _ (by omega) (fun x h => by simp [reaches, h]) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun x s h => (serve_calls fit r x s h).1) (finish_below _ forwards (fun _ => le_rfl) (fun _ => le_rfl) fun x y h _ => by simp [h])
  · exact reach_steps r sends _ _ le_rfl (fun x h => by simp [reaches, h]) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun x s h => (serve_calls fit r x s h).2)
      (finish_below _ sends (fun _ => le_rfl) (fun _ => le_rfl) fun x y _ h => by rw [h]; exact Bool.toNat_le _)
end Rime.Estimates.Repair.Still.Keygen.Cd
