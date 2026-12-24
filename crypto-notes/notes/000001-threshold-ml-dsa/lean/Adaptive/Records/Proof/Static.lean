import Adaptive.Records.Statement.Static
import Adaptive.Records.Proof.LinkTop
import Adaptive.Tables.Static.Main
/-! # Lasting links under static corruption -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Tables Net Link
open Quantum hiding mean mean_map mean_bind mean_const serve_map
open scoped ENNReal
variable {G I α K S T β γ : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] {L : Link N K S T} {E : Env G RG}
  {r : ℕ} {pub : L.box.Public} {fell : N.P → Prop}

/-! ## With logged signatures, no hidden pair is exposed in the real game -/
abbrev Stack (L : Link N K S T) (E : Env G RG) :=
  L.box.State × (Tab fun _ : (Fin 1 → K) × L.CT × N.Cell S T => L.Y) × L.Γ.Book L.n × E.σ
def whole (L : Link N K S T) (E : Env G RG) : (c : L.box.Call L.Side) → Stack L E → PMF (c.Reply L.box (Side.Reply L) × Stack L E) :=
  under (under (side L E) (keeps fun _ => unif L.Y)) (plain Box.State.point (Side.Reply L))
def part (s : Stack L E) : Keys L := (s.1, s.2.2.1)
theorem mean_whole (c : L.box.Call L.Side) (s : Stack L E) (φ) : mean (whole L E c s) φ =
    ev (side L E) (fun _ => unif L.Y) (plain Box.State.point (Side.Reply L) c s.1) s.2.1 s.2.2 fun y T u => φ (y.1, y.2, T, u) :=
  mean_map ..
/-- The code keeps the invariant on keys. -/
def Kept (E : Env G RG) (fell : N.P → Prop) (pub : L.box.Public) (q : L.Code β) : Prop :=
  ∀ s, Safe fell pub (part s) → ∀ r ∈ (lawWith (whole L E) q s).support, Safe fell pub (part r.2)
theorem kept_pure (a : β) : Kept E fell pub (pure a) := fun s h r m => by rw [mem_lawWith_pure.1 m]; exact h
theorem Kept.bind {q : L.Code β} {f : β → L.Code γ} (h : Kept E fell pub q) (hf : ∀ a, Kept E fell pub (f a)) :
    Kept E fell pub (q >>= f) := fun s i r m => let ⟨x, a, b⟩ := mem_lawWith_seq.1 m; hf _ _ (h s i x a) r b
theorem Kept.map {q : L.Code β} {f : β → γ} (h : Kept E fell pub q) : Kept E fell pub (f <$> q) := fun s i r m => by
  obtain ⟨x, a, rfl⟩ := mem_lawWith_map.1 m; exact h s i x a
theorem kept_ite {c : Prop} [Decidable c] {q q' : L.Code β} (h : Kept E fell pub q) (h' : Kept E fell pub q') :
    Kept E fell pub (if c then q else q') := by split <;> assumption
theorem same_part {c : L.box.Call L.Side} {s : Stack L E} (h : mean (whole L E c s) (fun r => ind (part r.2 ≠ part s)) = 0) :
    ∀ r ∈ (whole L E c s).support, part r.2 = part s := fun r m => not_not.1 ((mean_ind_eq_zero ..).1 h r m)
theorem kept_machine (p : Prog G RG β) : Kept E fell pub (machine p) := fun s i => by
  rw [machine, lawWith_via]
  refine lawWith_inv (Inv := fun s => Safe fell pub (part s)) (fun y s i r m => ?_) p i
  rw [lawWith_call] at m
  refine (same_part (c := .other (.inl y)) ?_ r m).symm ▸ i
  rw [mean_whole]
  simp only [Box.host, ev_map]
  exact (ev_up (g := side L E) (Sum.inl y) _).trans ((mean_map ..).trans ((mean_congr _ fun _ _ => ind_neg (not_not.2 rfl)).trans (mean_const ..)))
theorem kept_read (p ct z) : Kept E fell pub (Link.read p ct z) := Kept.map fun s i r m => by
  rw [lawWith_call] at m
  rw [same_part ?_ r m]; exact i
  rw [mean_whole]
  simp only [Box.host]
  split
  · refine (ev_bind (cell _) (fun y => pure (some y, s.1)) _).trans ?_
    simp only [ev_pure]
    rcases q : s.2.1 (s.1.point (fun _ => p) (ct, z)) with _ | v
    · rw [ev_none q]; exact (mean_congr _ fun _ _ => ind_neg (not_not.2 rfl)).trans (mean_const ..)
    · rw [ev_some q]; exact ind_neg (not_not.2 rfl)
  · exact (ev_ret ..).trans (ind_neg (not_not.2 rfl))
theorem kept_keys {p : Setting L β} (h : ∀ s, Safe fell pub s → Ends p s fun _ s => Safe fell pub s) : Kept E fell pub (keys p) :=
  fun s i r m => by
  rw [keys, lawWith_via] at m
  refine h _ i (r.1, part r.2) ?_
  refine Eq.subst (motive := fun l : PMF _ => (r.1, part r.2) ∈ l.support)
    (lawWith_abs (h' := ownLaw) part (fun x s => ext_mean fun φ => ?_) p s) ((PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩)
  rw [mean_map]
  rcases x with x | x | x
  · refine (congrArg (mean · _) (lawWith_call ..)).trans ((mean_whole ..).trans ?_)
    simp only [Box.host, ev_map]
    refine (ev_up (g := side L E) (Sum.inr x) _).trans ((mean_map ..).trans ?_)
    rw [← mean_own E.answer (.sig x) (part s) s.2.2.2 fun r => φ r.1, own, mean_lawWith_map]; rfl
  all_goals exact (congrArg (mean · _) (lawWith_call ..)).trans ((mean_whole ..).trans ((ev_ret ..).trans (mean_pure ..).symm))
theorem kept_code (hf : ∀ s, N.fell s = fell) (x : L.Call) (s) : Kept E fell pub (code pub x s) := by
  have acc (e u) : Kept E fell pub (keys (accept (N.fell s.1) pub e u)) :=
    hf s.1 ▸ kept_keys fun _ h => ends_mono (h.accept e u) fun _ _ => And.left
  rcases x with x | ⟨k, ct, z⟩ | x | ⟨x, w, i, k⟩ | ⟨x, w, p, k, t, c⟩
  · exact (kept_machine _).map
  · exact (kept_read _ _ _).map
  · exact Kept.map (hf s.1 ▸ kept_keys fun _ h => h.admin x)
  · refine kept_ite ((acc _ _).bind fun o => ?_) (kept_pure _)
    split
    exacts [Kept.map ((kept_read _ _ _).bind fun _ => (kept_read _ _ _).bind fun _ => kept_pure _), kept_pure _]
  · refine kept_ite ((acc _ _).bind fun o => ?_) (kept_pure _)
    rcases o with _ | y
    · exact kept_pure _
    · refine Kept.bind ((kept_read _ _ _).bind fun _ => (kept_read _ _ _).bind fun _ => kept_pure _) fun b => ?_
      rcases b with _ | b
      exacts [kept_pure _, (kept_machine _).map]
theorem kept_serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → L.Code (R x × σ)} (hh : ∀ x s, Kept E fell pub (h x s))
    (p : Prog Q R β) (s : σ) : Kept E fell pub (p.serve h s) := fun t i =>
  lawWith_serve_inv (Inv := fun _ t => Safe fell pub (part t)) (fun x s u j => hh x s u j) p (t := t) i
theorem open_iff {C : Set N.P} {e : L.E} : Open (· ∈ C) e ↔ e ∉ L.hidden C := by
  simp only [Open, Link.hidden, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not]
theorem point_le {A : L.Foe} {a q d h n} (f : Fits E A a q d h n) {C : Set N.P} (hf : ∀ s, N.fell s = (· ∈ C)) :
    Box.chance Box.State.point (L.Γ.beside L.n True E) (player r A) id ≤
      Box.intact (L.hidden C) (L.Γ.beside L.n True E) (player r A) id := by
  rw [intact_eq, Box.chance, pr_id]
  refine ENNReal.toReal_mono (Common.mean_ne_top _ fun _ => endOf_le_one) ((law_drawn ..).trans_le (mean_mono _ fun z _ => ?_))
  refine (endOf_eq (E := L.Γ.beside L.n True E) (plain Box.State.point (Side.Reply L)) _ (Tables.start z) fun a _ => a).trans_le
    (le_trans (mean_mono _ fun u hu => mean_mono _ fun y m => ind_mono fun w => ⟨w, fun e he x => ?_⟩) (endOf_eq ..).ge)
  obtain ⟨b, hb, hu'⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  obtain ⟨e', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu'
  rw [lawWith_serve, PMF.mem_support_map_iff] at m
  obtain ⟨y', m', rfl⟩ := m
  have keep : Kept E (· ∈ C) (Tables.start z).pub ((player r A).shadow (Tables.start z).pub) := by
    simp only [player, Attacker.shadow, shadow_after, ← Prog.bind_eq]
    refine (kept_machine _).bind fun y => (kept_keys fun s h => ends_aux fun r m => ?_).bind fun vk s i => ?_
    · rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
    · rw [← (shadow_serve _ (f.counts.2 _) (fun _ u => stays_plain (code_pointwise f.oracle) u) _ _).lawWith_eq]
      exact ((kept_serve (kept_code hf) _ _).bind fun _ => (kept_machine _).map) s i
  exact open_iff.1 ((keep (Tables.start z, fun _ => none, ⟨k, [], ∅⟩, e')
    ⟨rfl, fun _ x => False.elim x, fun _ x => False.elim x, by simp [part], by simp [part]⟩ y' m').seen e x) he

/-! ## The table game that starts exposed is the game on records around the relay -/
variable [Fintype K] [Nonempty K] {H : Finset L.E}
abbrev dealt (H : Finset L.E) (z : L.box.Coins) : L.box.State := { Tables.start z with seen := {e | e ∉ H} }
theorem relayFor_run (B : L.Input → Prog L.Call Call.Reply α) (i) : (L.relayFor H).run B i = aside (fun _ => unif L.Y)
    (sample (L.Γ.start L.n) >>= fun b => sample (unif L.box.Coins) >>= fun z => up (.pub .look) >>= fun v =>
      (B (i, (dealt H z).pub, fun j => (b.key j).1)).serve Held.host ⟨v, dealt H z, b⟩ >>= fun y => pure y.1) := rfl
theorem law_relayFor {o : N.Real S T → Bool} {c : L.Call → Bool} (look : o (.pub .look) = false)
    (hh : ∀ x s, (Held.host x s).Calls (Sum.elim o fun _ => false) (c x).toNat) {B : L.Input → Prog L.Call Call.Reply α} {n}
    (hB : ∀ j, Law.Calls c (B j) n) (i) : Law.Calls o ((L.relayFor H).run B i) n := by
  rw [relayFor_run]
  refine law_aside _ fun b _ z _ => ⟨by simp [look], fun v => ?_⟩
  exact Law.calls_mono (Law.calls_map.2 (law_serve hh (hB _) _)) (by simp [look])
theorem opened_records {A : L.Foe} {a q d h n} (f : Fits E A a q d h n) (hH : ∀ s, ∀ e ∉ H, Open (N.fell s) e) :
    Textbook.pr ((L.Γ.beside L.n True E).law ((Box.opened H Prop).run (player r A).shadow ())) id =
      E.Pr ((Net.real r).run ((L.relayFor H).run A.shadow) ()) := by
  rw [pr_id, Env.Pr, real_run, pr_aside]
  refine congrArg _ ?_
  let W (a : α) (σ : N.St) (u : N.Tally S) (e : E.σ) := mean (lawWith E.answer (N.win a σ) e) fun y => ind (y.1 ∧ u.2 ≤ r)
  have left : (L.Γ.beside L.n True E).law ((Box.opened H Prop).run (player r A).shadow ()) True =
      mean (L.Γ.start L.n) fun b => mean E.start fun e => mean (unif L.box.Coins) fun z =>
        evG E ((player r A).shadow (dealt H z).pub) (dealt H z) (fun _ => none) (b, e) fun w _ _ _ => ind w := by
    refine (pr_aside (L.Γ.beside L.n True E) _).trans ((mean_bind ..).trans (mean_congr _ fun b _ => (mean_map ..).trans
      (mean_congr _ fun e _ => (ev_draw ..).trans (mean_congr _ fun z _ => ?_))))
    exact (ev_bind (g := side L E) (ν := fun _ => unif L.Y) (((player r A).shadow (dealt H z).pub).serve (boxed L) (dealt H z))
      (fun w => pure w.1) _).trans (congrArg _ (funext fun _ => funext fun _ => funext fun _ => ev_pure ..))
  rw [left, mean_comm]
  refine mean_congr _ fun e _ => ?_
  simp only [ev_bind, ev_map, ev_left]
  have inner (b z) : evG E ((player r A).shadow (dealt H z).pub) (dealt H z) (fun _ => none) (b, e) (fun w _ _ _ => ind w) =
      mean (lawWith E.answer N.start e) fun y => evG E ((A.shadow (y.1.1, (dealt H z).pub, fun j => (b.key j).1)).serve (code (dealt H z).pub)
        (y.1.2, fun _ => [], 0)) (dealt H z) (fun _ => none) (b, y.2) fun w _ _ u => W w.1 w.2.1 w.2.2 u.2 := by
    simp only [player, Attacker.shadow, shadow_after, ← Prog.bind_eq, evG_bind, evG_machine, evG_keys, aux, lawWith_call, ownLaw, mean_pure]
    refine mean_congr _ fun y _ => ?_
    rw [← evG_alike (shadow_serve _ (f.counts.2 _) (fun _ u => stays_plain (code_pointwise f.oracle) u) _ _), ← Prog.bind_eq, evG_bind]
    congr 1; funext w m Y u
    exact (evG_map ..).trans (evG_machine ..)
  simp only [inner]
  rw [mean_congr _ fun b _ => mean_comm .., mean_comm]
  refine mean_congr _ fun y _ => ?_
  simp only [ev, mean_lawWith_serve, relayFor_run, aside, mean_lawWith_map]
  symm
  refine (ev_bind (g := under (under E.answer (keeps Cell.law)) records) (ν := fun _ => unif L.Y) (T := fun _ => none)
    (e := ((y.1.2, fun _ => [], 0), fun _ => none, y.2)) _ _ fun a _ t => W a t.1.1 t.1.2 t.2.2).trans ((ev_sample ..).trans (mean_congr _ fun b hb => ?_))
  simp only [ev_bind, ev_sample, ev_pure]
  refine mean_congr _ fun z _ => (evL_up _ _).trans ?_
  simp only [evR, records, ev_map, ev_left, Net.pub, mean_lawWith_pure]
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact (link_run (s := ⟨N.shown y.1.2, dealt H z, ⟨k, [], ∅⟩⟩) f.grows _ W y.2
    ⟨rfl, ⟨rfl, hH _, fun _ x => False.elim x, by simp, by simp⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).symm
theorem lastsFixed : LastsFixed := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f C hC P H μ search p
  have hf (s) : N.fell s = (· ∈ C) := funext fun p => propext (hC s p)
  obtain ⟨s1, ⟨s2, s3⟩, -⟩ := steps G I α K S T RG N L E r A a q d h n f
  have g := Tables.namedAhead.1 K _ Prop _ L.box _ P _ q d (2 * h) s2 s3 H id fun _ _ _ _ _ a b => L.apart _ _ (a.2.symm.trans b.2)
  have t := realizes G I α S T RG N r ((L.relayFor H).run A.shadow) E n f.grows
    (law_relayFor rfl (calls_held _ rfl (fun _ => rfl) (fun _ => id) (fun _ _ => False.elim ∘ by simp) fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩) f.opens)
  simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at g
  rw [opened_records f fun s e m => hf s ▸ open_iff.2 m] at g
  refine s1.trans ?_
  rw [add_comm]
  refine add_le_add_right (((point_le f hf).trans g).trans (add_le_add_right ?_ _)) _
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left t _)) _) 2
theorem thriftyFixed : ThriftyFixed := by
  intro G I α K S T RG N _ _ _ _ L E r A a q d h n f H
  refine ⟨fun e i => ?_, fun B i k => ⟨fun o hB => ?_, fun hB => ?_⟩⟩
  · have := (Tables.namedAhead.2 K _ Prop _ L.box _ (player r A) _ q d (2 * h) (player_meets f) (tabled_beside (logs := True) f.tabled) H id e).2.2 0
    refine (congrArg (Law.Calls · _ 0) (funext ?_)).mp (this (fun pub => ?_) i)
    · rintro ((_ | _) | _) <;> rfl
    obtain ⟨c1, c2, c3⟩ := calls_code (L := L) (pub := pub) (o := (· matches .open ..)) (w := 0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => le_rfl
    refine (congrArg (Law.Calls · _ 0) (funext (g := (· matches .open ..)) fun c => by cases c <;> rfl)).mpr ?_
    refine (congrArg (Law.Calls _ · 0) ((skel_after ..).trans (congrArg _ (funext fun _ => (skel_after ..).trans
      (congrArg _ (funext fun _ => skel_served ..)))))).mpr ?_
    have c4 {β} (p : Prog L.Call Call.Reply β) (s) : (p.serve (code pub) s).Calls (· matches .open ..) 0 :=
      Prog.Calls.serve (k := 0) (m := 0) (fun x s => (c3 x s).mono (by simp)) (Prog.Calls.none p 0) s
    exact (Prog.Calls.bind (c1 _) fun _ => .bind (c2 _) fun _ => .bind (c4 _ _) fun _ => .map (c1 _)).law
  all_goals exact law_relayFor rfl (calls_held _ rfl (fun _ => rfl) (by rintro (_ | _ | _ | _) <;> exact id)
    (fun _ _ => False.elim ∘ by simp) fun _ _ _ _ _ _ => ⟨id, fun _ => id⟩) hB i
end Adaptive.Records
