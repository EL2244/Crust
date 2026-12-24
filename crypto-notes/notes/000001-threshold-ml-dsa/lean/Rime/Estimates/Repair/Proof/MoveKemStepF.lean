import Rime.Estimates.Repair.Proof.MoveKemCallsP
import Rime.Estimates.Repair.Proof.MoveKemRelF
import Rime.Estimates.Repair.Proof.MoveKemStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
omit M in
theorem leaves_andF {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem couple_lostF (x : Call T) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (h : s.lost = true) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) : CoupleF c x ((s, t), A) (((s, t), b), B) := by
  unfold CoupleF; dsimp only
  erw [host_lost h, hostL_lost false c h]
  have calls : Law.Calls markSpot (((·, s) <$> refused x : Mid T _).serve down t) 0 := by
    refine calls_serve_down (fun _ => true) ?_ t
    refine calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    cases x <;> first | trivial | exact calls_call _ (Nat.zero_le _)
  have lv : Leaves (fun y => y.1.2 = s) (((·, s) <$> refused x : Mid T _).serve down t) :=
    leaves_serve (P := fun y : _ × Over G => y.2 = s) (leaves_map _ fun _ => rfl) t
  refine ((LC.left (μ := Lasting.law) markSpot _ A B calls fun z hz => ?_).leaves lv).map fun r A₁ r' B₁ ⟨⟨e, ha, _, _⟩, hs⟩ => ?_
  · rcases z with z | o
    · simp [markSpot] at hz
    · exact ag o
  · subst e
    refine ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun hl => ?_⟩
    simp only [hs, h] at hl; exact absurd hl (by simp)
omit M in
theorem sent_checkedF {lv : ℕ} {s : Over G} {r : RecoveryData G} {no : β} {f : Dig → Over G → Mid T (β × Over G)}
    (hf : ∀ gid pub, Leaves (fun y => y.2.sent = s.sent) (f gid { s with near := (gid, pub) :: s.near })) :
    Leaves (fun y => y.2.sent = s.sent) (checked lv s r no f) := by
  unfold checked
  refine leaves_bind (leaves_true _) fun o _ => ?_
  rcases o with _ | g
  · rfl
  · dsimp only; split
    · rfl
    · exact hf _ _
theorem sent_actF {x : Call T} (s : Over G) (h1 : ∀ k r q, x ≠ .publish k r q) (h2 : ∀ n q ek, x ≠ .give n q ek)
    (h3 : ∀ k r q l, x ≠ .take k r q l) (h4 : ∀ h w y, x ≠ .other h w y) :
    Leaves (fun y => y.2.sent = s.sent) (act 1 x s) := by
  have mp {γ : Type} {p : Mid T γ} {f : γ → x.Reply × Over G} (hf : ∀ a, (f a).2.sent = s.sent) :
      Leaves (fun y : x.Reply × Over G => y.2.sent = s.sent) (f <$> p) := leaves_map _ hf
  have jn (s₁ : Over G) (e : s₁.sent = s.sent) (ok : Bool) (h : Home G) (gid : Dig) (i : Party G) :
      (s₁.join ok h gid i).sent = s.sent := by unfold Over.join; split <;> exact e
  cases x with
  | ora z => exact mp fun _ => rfl
  | name p => show Leaves _ (if _ then _ else _); split; exacts [mp fun _ => rfl, rfl]
  | start i => exact mp fun _ => rfl
  | step m r => exact mp fun _ => rfl
  | recover i r =>
    show Leaves _ (if _ then _ else _); split
    · exact sent_checkedF fun gid pub => mp fun _ => jn ({ s with near := (gid, pub) :: s.near }) rfl _ _ _ _
    · rfl
  | request n l y => exact mp fun _ => rfl
  | away i y => exact mp fun _ => by split <;> rfl
  | reload k' r q b =>
    show Leaves _ (if _ then _ else _); split
    · refine sent_checkedF fun gid pub => ?_
      split
      · rfl
      · split
        · cases (({ s with near := (gid, pub) :: s.near } : Over G).lids.find? fun o => o.k = k' ∧ o.gid = gid ∧ o.q = q ∧ o.b = b) with
          | none => rfl
          | some o => exact mp fun _ => jn ({ s with near := (gid, pub) :: s.near }) rfl _ _ _ _
        · refine leaves_bind (leaves_true _) fun o _ => ?_
          cases o with
          | none => rfl
          | some y => exact mp fun _ => jn ({ s with near := (gid, pub) :: s.near }) rfl _ _ _ _
    · rfl
  | bare k' y => exact mp fun _ => rfl
  | publish k' r q => exact (h1 k' r q rfl).elim
  | give n q ek => exact (h2 n q ek rfl).elim
  | take k' r q l => exact (h3 k' r q l rfl).elim
  | other h w y => exact (h4 h w y rfl).elim
theorem couple_actF {x : Call T} {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (hl : s.lost = false) (g : GoodF s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (h1 : ∀ k r q, x ≠ .publish k r q)
    (h2 : ∀ n q ek, x ≠ .give n q ek) (h3 : ∀ k r q l, x ≠ .take k r q l) (h4 : ∀ h w y, x ≠ .other h w y) :
    CoupleF c x ((s, t), A) (((s, t), b), B) := by
  unfold CoupleF; dsimp only
  erw [host_live hl, hostL_live false c hl, act_two s h2 h3, lastAct_up s h1 h2 h3, serve_up, Functor.map_map]
  have calls : Law.Calls markF ((act 1 x s).serve down t) 0 :=
    calls_serve_down _ (calls_actP (fun sp : Spot G => (Shaped sp).isSome || isKey sp) (fun _ _ => rfl) s h1 h2 h3 h4) t
  have lv := leaves_serve (H := down) (P := fun y : x.Reply × Over G => (Calm s y.2 ∨ y.2.lost = true) ∧ y.2.sent = s.sent)
    (leaves_andF (calm_act s h1 h2 h3 h4) (sent_actF s h1 h2 h3 h4)) t
  refine ((LC.left (μ := Lasting.law) markF _ A B calls fun z hz => ?_).leaves lv).map
    fun r A₁ r' B₁ ⟨⟨e, ha, hb, hw⟩, hs, hsent⟩ => ?_
  · rcases z with sp | o
    · exact g.same sp fun hm => by have := g.moved hm; rw [hz] at this; cases this
    · exact ag o
  · subst e
    refine ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun hl' => ?_⟩
    rcases hs with hs | hs
    · exact g.kept hs hsent ha hb hw
    · simp [hs] at hl'
theorem couple_checkedF {s : Over G} (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G))
    (f' : Dig → Over G → Top T (β × Over G)) (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (g : GoodF s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o)))
    (hf : ∀ gid pub (t₁ : Still.State T) (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)), gid ∉ s.far →
      GoodF { s with near := (gid, pub) :: s.near } b.1 A₁ B₁ → (∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) →
      LC law3 law5 ((f gid { s with near := (gid, pub) :: s.near }).serve down t₁) A₁
        ((f' gid { s with near := (gid, pub) :: s.near }).serve (downL false c) (t₁, b)) B₁ PostF) :
    LC law3 law5 ((checked 2 s r no f).serve down t) A ((lastChecked s r no f').serve (downL false c) (t, b)) B PostF := by
  rw [checked_two]
  unfold checked lastChecked
  rw [Keygen.serve_bind', Keygen.serve_bind', serve_up, bind_map_left]
  have calls : Law.Calls markF ((s.params.elim (pure none) fun p => text (.inr 0) (check p r) : Mid T _).serve down t) 0 := by
    refine calls_serve_down (fun sp => (Shaped sp).isSome || isKey sp) ?_ t
    cases s.params with
    | none => trivial
    | some p => exact calls_textP _ (fun _ _ => rfl) _ (calls_check p r)
  refine (LC.left (μ := Lasting.law) markF _ A B calls fun z hz => ?_).bind fun r₁ A₁ r₁' B₁ kp => ?_
  · rcases z with sp | o
    · exact g.same sp fun hm => by have := g.moved hm; rw [hz] at this; cases this
    · exact ag o
  · obtain ⟨e, ha, hb, hw⟩ := kp; subst e
    rcases r₁ with ⟨o, t₁⟩
    rcases o with _ | gr
    · exact .pure ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun _ => g.kept (Calm.refl s) rfl ha hb hw⟩
    · dsimp only; split_ifs with hc
      · exact .pure ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun h => by simp at h⟩
      · exact hf gr.gid r.publicValues t₁ A₁ B₁ (fun h => hc ⟨le_rfl, .inl h⟩)
          (g.kept (calm_near s _ _ fun h => hc ⟨le_rfl, .inl h⟩) rfl ha hb hw) fun o => ha (.inr o) rfl
theorem GoodF.calm {s s' : Over G} {bk : Bk G} {A A' : Tab (V3 T)} {B B' : Tab (V5 T)} (g : GoodF s bk A B) (k : Calm s s')
    (hsent : s'.sent = s.sent)
    (hs : ∀ z gid, Shaped z = some gid → gid ∉ s'.far → A' (.inl z) = A (.inl z) ∧ B' (.inl (.inl z)) = B (.inl (.inl z)))
    (hm : ∀ z, MovedF s z → A' (.inl z) = A (.inl z)) (hu : ∀ z, ¬ MovedF s z → A' (.inl z) = B' (.inl (.inl z)))
    (hk : ∀ m, A' (.inl (.key m)) = A (.inl (.key m)) ∧ B' (.inl (.inl (.key m))) = B (.inl (.inl (.key m))))
    (hw : ∀ w, B' (.inr w) = B (.inr w)) : GoodF s' bk A' B' := by
  obtain ⟨kp, kg, ks, kf, kn, kx, knf⟩ := k
  have ml : ∀ z, MovedF s' z ↔ MovedF s z := fun z => by simp only [MovedF, Moved, kp, kg, hsent]
  have m1 : ∀ z, Moved s' z ↔ Moved s z := fun z => by simp only [Moved, kp, kg]
  have lb : label s' = label s := by funext d; simp only [label, ks]
  have near : ∀ g₀, g₀ ∈ s.near.map (·.1) → g₀ ∈ s'.near.map (·.1) := fun g₀ h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact List.mem_map_of_mem (kn y hy)
  have mv : ∀ z, Moved s z → A' (.inl z) = A (.inl z) := fun z h => hm z (.inl h)
  refine ⟨g.keys.trans kp.symm, fun z hz => hu z (by rwa [ml] at hz), fun l hl => ?_, fun d hd => ?_, fun l hl => ?_,
    fun l d hn => ?_, fun e he => ?_, g.nodup, fun z gid e hf hm' => ?_, fun l hl => ?_, fun d hd => ?_, fun y hy => ?_,
    fun y hy => ?_, fun d => kg ▸ g.cap d, kg ▸ g.giftsNodup, fun g₀ h h' => g.disj g₀ (knf g₀ h h').1 (knf g₀ h h').2, ?_,
    fun m hm' => ?_, fun m => (hk m).2.trans (g.keyNone m)⟩
  · rw [kp] at hl; rw [mv _ (.inl ⟨l, hl, rfl⟩), hw]; exact g.seed l hl
  · rw [kg] at hd; obtain ⟨l, e, h⟩ := g.coin d hd
    refine ⟨l, by rw [lb]; exact e, ?_⟩
    rw [mv _ (.inr ⟨d, hd, rfl⟩), hw]; exact h
  · rw [hw]; exact g.seedNone l (by rwa [kp] at hl)
  · rw [hw] at hn; exact g.coinMade l d hn
  · obtain ⟨h1, h2, x, m, h3, h4, h5, h6⟩ := g.made e he
    exact ⟨by rw [kg]; exact h1, by rw [lb]; exact h2, x, m, by rw [hw]; exact h3, by rw [hw]; exact h4, h5, h6⟩
  · rw [(hs z gid e hf).2]; exact g.fresh z gid e (fun h => hf (kf gid h)) (by rwa [m1] at hm')
  · rw [kp] at hl; exact ⟨near _ (g.pairs l hl).1, (g.pairs l hl).2⟩
  · rw [kg] at hd; obtain ⟨h1, h2, h3, h4⟩ := g.gifts d hd; exact ⟨near _ h1, h2, h3, by rw [lb]; exact h4⟩
  · rcases kx y hy with h | h
    · exact ⟨(g.signers y h).1, near _ (g.signers y h).2⟩
    · exact h
  · rw [ks] at hy; obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
    exact ⟨by rw [kp]; exact h1, x, by rw [hw]; exact h2, h3⟩
  · rw [hsent]
    exact g.sent.imp fun {o e} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by rw [kg]; exact h2, h3, h4, by rw [(hk _).1]; exact h5⟩
  · rw [(hk m).1]; exact g.keyFresh m (by rwa [hsent] at hm')
end Rime.Estimates.Repair.Moves.Kem
