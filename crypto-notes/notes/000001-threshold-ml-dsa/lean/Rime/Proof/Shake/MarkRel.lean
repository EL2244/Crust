import Rime.Proof.Shake.MarkStep
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ)))
  (G : (z : Hash) → Ans C.L z) (S : Coded C.L VK σ)
theorem ev_each {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ (n : ℕ) (f : Fin n → Prog Z V β), ev g (each n f) = fun i => ev g (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    simp only [each, ev_bind, ev_pure, ev_each g n]
    funext i; cases i using Fin.cases <;> rfl
theorem ev_value (u) : ev G (value C u) = (Live.val (tab C G) u).getD 0 := by
  rw [value, ev_map]; exact congrArg (·.getD 0) (sval_up C G u)
def markOf (vk : VK) (c : String) (d : Dig) (s : σ) : Mark σ :=
  if vf (W := marked W₀ lab σ) C G S vk c d s then (((context c, d.bytes), 0), some s) else bad
theorem ev_toMark (vk c d s) : ev G (toMark C S vk c d s) = markOf C G S vk c d s := by
  rw [toMark, ev_map, markOf]; congr
theorem markOf_iff {c : String} (hc : context c ≠ []) (vk d s) :
    (markOf C G S vk c d s).1.1 = (context c, d.bytes) ↔ vf (W := marked W₀ lab σ) C G S vk c d s := by
  unfold markOf
  split
  · simp [*]
  · simp only [bad, Prod.mk.injEq, *, iff_false]; exact fun e => hc e.1.symm
theorem cert_ne : context "certify" ≠ [] := by decide
theorem round_ne : context "round" ≠ [] := by decide
variable (x : Tests) (p : Description (setting ρ (marked W₀ lab σ))) (seed : Key) (i : Fin ρ.n)
def recOf (r : Rec ρ (marked W₀ lab σ) σ) : RecoveryData (setting ρ (marked W₀ lab σ)) :=
  ⟨r.V, r.pub, fun j => ((r.seals j).1, markOf C G S (p.keys j) "certify" (certified p (tab C G) r.V r.pub j (r.seals j).1) (r.seals j).2)⟩
theorem ev_markRec (r) : ev G (markRec C S p r) = recOf C G S p r := by
  simp only [markRec, ev_bind, ev_map, ev_each, ev_value, ev_toMark, val_named, val_H, Option.getD_some]; rfl
theorem check_eq (r) : Live.val (tab C G) (Rime.check p (recOf C G S p r)) = sval C G (check C S p r) := by
  rw [val_check, sval_check]
  refine if_congr (and_congr .rfl (forall_congr' fun j => ?_)) rfl rfl
  exact decide_eq_true_iff.trans (markOf_iff C G S cert_ne ..)
theorem recover_eq (r) : Live.val (tab C G) (Rime.recover p seed i (recOf C G S p r)) = sval C G (recover C S p seed i r) := by
  rw [val_recover, sval_recover, check_eq]; rfl
theorem val_mark (c m rnd) : Live.val (tab C G) (Model.identitySign (W := marked W₀ lab σ) seed c m rnd) =
    some (((context c, m.bytes), rnd), none) := val_sign ..

def Runs : Stage ρ.n σ → Option (Run ρ (marked W₀ lab σ) σ) → Option (Rime.Run (setting ρ (marked W₀ lab σ))) → Prop
  | .off, a, _ => a = none
  | .live, a, a' => ∃ b, a = some (.other b) ∧ a' = some b ∧ NotTwo b
  | .wait e s mr, a, a' => ∃ run rs m, let vw := first (tab C G) p e
      a = some (.two run rs vw e (m, s)) ∧ a' = some (.two run rs vw e (m, mr)) ∧
      mr.1.1 = (context "round", (digest (tab C G) vw i m).bytes)
def settled (r : Reply ρ (marked W₀ lab σ) σ) : Option (Model.Message ρ (marked W₀ lab σ)) →
    Option (Sent ρ (marked W₀ lab σ) σ) × Stage ρ.n σ
  | some (.two (m, mr)) => let s := sg (W := marked W₀ lab σ) C G S seed mr.1.1.1 mr.1.1.2 mr.1.2
      (s.map fun s => .two (m, s), match r, s with | .one e, some s => .wait e s mr | _, _ => .off)
  | some (.certification vw pub (b, mr)) =>
      ((sg (W := marked W₀ lab σ) C G S seed mr.1.1.1 mr.1.1.2 mr.1.2).map fun s => .sealed vw pub (b, s), .off)
  | some y => (bare y, .live)
  | none => (none, .off)
def Agrees (r : Reply ρ (marked W₀ lab σ) σ) (o : Option (Sent ρ (marked W₀ lab σ) σ × Option (Run ρ (marked W₀ lab σ) σ)))
    (o' : Option (Model.Message ρ (marked W₀ lab σ) × Option (Rime.Run (setting ρ (marked W₀ lab σ))))) : Prop :=
  let y := settled C G S seed r (o'.map (·.1)); y.1 = o.map (·.1) ∧ Runs C G p i y.2 (o.bind (·.2)) (o'.bind (·.2))
theorem agrees_none (r) : Agrees C G S p seed i r none none := ⟨rfl, rfl⟩
theorem agrees_live (b r) (hb : NotTwo b) : Agrees C G S p seed i r (sval C G (round x C S p seed i (.other b) r))
    (Live.val (tab C G) (Model.round x p seed i b (ev G (markReply C S p i .live r)))) := by
  cases r with
  | one e =>
    cases b <;> try exact agrees_none ..
    refine round_one (tab C G) x p seed i .. ▸ sround_one C G S x p seed i .. ▸ ?_
    cases h : Live.val (tab C G) (toTwo ..) with
    | none => exact agrees_none ..
    | some y =>
      obtain ⟨a, b⟩ := two_of _ _ _ _ _ _ _ _ _ h
      rw [Option.bind_some, Option.bind_some]; erw [val_mark]
      simp only [Option.map_some, Agrees, settled]
      cases sg .. with
      | none => exact ⟨rfl, rfl⟩
      | some s => exact ⟨rfl, _, _, y.2.1, by rw [← a]; rfl, by rw [← a]; rfl, by rw [← a, ← b]⟩
  | two e => cases b <;> first | exact agrees_none .. | exact (hb _ _ _ _ _ rfl).elim
  | three e l =>
    rw [sround_three]
    change Agrees C G S p seed i _ _ (Live.val (tab C G) (Model.round x p seed i b (.three e l)))
    cases h : Live.val (tab C G) (Model.round x p seed i b (.three e l)) with
    | none => exact agrees_none ..
    | some y =>
      obtain ⟨op, c, rfl, hc⟩ := round_three _ _ _ _ _ _ _ _ _ h
      exact ⟨rfl, c, rfl, rfl, hc⟩
  | four e =>
    cases b <;> try exact agrees_none ..
    refine round_four (tab C G) x p seed i .. ▸ sround_four C G S x p seed i .. ▸ ?_
    cases Live.val (tab C G) (toCert ..) with
    | none => exact agrees_none ..
    | some y =>
      rw [Option.bind_some, Option.bind_some]; erw [val_mark]
      simp only [Option.map_some, Agrees, settled]
      cases sg .. <;> exact ⟨rfl, rfl⟩
theorem agrees_wait (run rs e₁ m s mr r) (h : mr.1.1 = (context "round", (digest (tab C G) (first (tab C G) p e₁) i m).bytes)) :
    Agrees C G S p seed i r (sval C G (round x C S p seed i (.two run rs (first (tab C G) p e₁) e₁ (m, s)) r))
    (Live.val (tab C G) (Model.round x p seed i (.two run rs (first (tab C G) p e₁) e₁ (m, mr))
      (ev G (markReply C S p i (.wait e₁ s mr) r)))) := by
  cases r <;> try exact agrees_none ..
  rename_i e
  let vw := first (tab C G) p e₁
  let mk (j) := markOf C G S (p.keys j) "round" (digest (tab C G) vw j (e j).1) (e j).2
  have ev' : ev G (markReply C S p i (.wait e₁ s mr) (.two e)) = .two fun j =>
      ((e j).1, if j = i then (if (e j).2 = s ∧ (mk j).1.1 = mr.1.1 then mr else bad) else mk j) := by
    simp only [markReply, ev_bind, ev_map, ev_each, ev_value, ev_toMark, ev_pure, val_bind, val_H, val_view, val_round,
      Option.bind_some, Option.getD_some]; rfl
  rw [ev', round_two, sround_two]
  have mr_ne : mr ≠ bad := fun c => round_ne (by rw [c] at h; exact (congrArg Prod.fst h).symm)
  have key : ((((e i).1, if i = i then (if (e i).2 = s ∧ (mk i).1.1 = mr.1.1 then mr else bad) else mk i) = (m, mr)) ∧
      ∀ j, decide ((if j = i then (if (e j).2 = s ∧ (mk j).1.1 = mr.1.1 then mr else bad) else mk j).1.1 =
        (context "round", (digest (tab C G) vw j (e j).1).bytes)) = true) ↔
      (e i = (m, s) ∧ ∀ j, vf (W := marked W₀ lab σ) C G S (p.keys j) "round" (digest (tab C G) vw j (e j).1) (e j).2) := by
    simp only [if_true, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have d : (e i).2 = s ∧ (mk i).1.1 = mr.1.1 := by by_contra n; rw [if_neg n] at b; exact mr_ne b.symm
      refine ⟨Prod.ext a d.1, fun j => (markOf_iff C G S round_ne ..).1 ?_⟩
      by_cases hj : j = i
      · subst hj; exact d.2.trans (h.trans (by rw [a]))
      · simpa only [if_neg hj] using c j
    · rintro ⟨a, c⟩
      have d : (e i).2 = s ∧ (mk i).1.1 = mr.1.1 :=
        ⟨by rw [a], ((markOf_iff C G S round_ne ..).2 (c i)).trans (by rw [h, a])⟩
      refine ⟨⟨by rw [a], if_pos d⟩, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [if_pos rfl, if_pos d, h, a]
      · rw [if_neg hj]; exact (markOf_iff C G S round_ne ..).2 (c j)
  by_cases c : e i = (m, s) ∧ ∀ j, vf (W := marked W₀ lab σ) C G S (p.keys j) "round" (digest (tab C G) vw j (e j).1) (e j).2
  · rw [if_pos c, if_pos (key.2 c)]
    cases h3 : Live.val (tab C G) (toThree ..) with
    | none => exact agrees_none ..
    | some y => exact ⟨rfl, y.2.2, rfl, rfl, three_of _ _ _ _ _ _ _ _ _ _ h3⟩
  · rw [if_neg c, if_neg (mt key.1 c)]; exact agrees_none ..
theorem agrees {st a a'} (h : Runs C G p i st a a') (hs : st ≠ .off) (r) : ∃ b b', a = some b ∧ a' = some b' ∧
    Agrees C G S p seed i r (sval C G (round x C S p seed i b r))
      (Live.val (tab C G) (Model.round x p seed i b' (ev G (markReply C S p i st r)))) := by
  cases st with
  | off => exact (hs rfl).elim
  | live => obtain ⟨b, rfl, rfl, hb⟩ := h; exact ⟨_, _, rfl, rfl, agrees_live C G S x p seed i b r hb⟩
  | wait e s mr => obtain ⟨run, rs, m, rfl, rfl, h⟩ := h; exact ⟨_, _, rfl, rfl, agrees_wait C G S x p seed i run rs e m s mr r h⟩
variable {S} (h : S.Each Drawless)
include h
theorem noDraw_toMark (vk c d s) : NoDraw (toMark C S vk c d s) := Live.noDraw_map _ (noDraw_of (h.2.2 ..))
omit h in
theorem noDraw_value {u} (hu : Sure u) : NoDraw (value C u) := Live.noDraw_map _ (Still.up hu)
theorem noDraw_markRec (r) : NoDraw (markRec C S p r) :=
  Live.noDraw_bind (noDraw_value C (sure_named p _ _)) fun _ => Live.noDraw_map _ (noDraw_each fun _ => Live.noDraw_map _
    (Live.noDraw_bind (noDraw_value C (Sure.H _)) fun _ => noDraw_toMark C h ..))
theorem noDraw_markReply (st r) : NoDraw (markReply C S p i st r) := by
  cases st <;> cases r <;> try trivial
  exact Live.noDraw_bind (noDraw_value C ((Sure.H _).bind fun _ => sure_view ..)) fun _ => Live.noDraw_map _ (noDraw_each fun _ =>
    Live.noDraw_bind (noDraw_value C (sure_round _ _ _)) fun _ => Live.noDraw_bind (noDraw_toMark C h ..) fun _ => trivial)
end Rime.Shake.Mk
