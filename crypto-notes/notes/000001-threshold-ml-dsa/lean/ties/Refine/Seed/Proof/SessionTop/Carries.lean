import Refine.Seed.Proof.SessionTop.CarriesForge
import Refine.Seed.Proof.SessionTop.Machine

/-! # SessionTop: Carries

Until two inputs of the digests meet or a signature is forged, the code answers as the machine on bytes does
(CodeIsMachine), and so does the wrapper under the game with a real KEM. A forgery gives the reduction a win. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop Finset
open _root_.Seed (share)
open _root_.Seed.Tree (prob prob_ne_top prob_mono)
open _root_.Seed.Session.Real (Secrets KCall State stateOf answerOf answer_at RW kPlay prob_share toReal_or)

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {α : Type} (real : Bool) (y : CDraws st G)

/-- The game with a real KEM as a host on its list of calls. -/
def kH (u : Secrets (frame st G) × Z st G) (k : KCall (frame st G) Dig) (ks : List (KCall (frame st G) Dig)) :
    k.Reply Key × List (KCall (frame st G) Dig) := (answerOf (secured u.1) real u.2 ks k, k :: ks)
/-- The wrapper's answers and state under that game, with the calls that it has made. -/
def joined (c : CCall st G) (s : Shadow st G × List (KCall (frame st G) Dig)) :
    c.Reply × Shadow st G × List (KCall (frame st G) Dig) :=
  let r := ev (kH real y.1) (host y.2.2 y.2.1 c s.1) s.2
  (r.1.1, r.1.2, r.2)
def firstShadow : Shadow st G := ⟨Classical.arbitrary _, fun _ => {}, fun _ => dig st.sid, ∅, ∅⟩
abbrev joinedAfter (cs : List (CCall st G)) := _root_.Seed.Tree.run (joined real y) (firstShadow, []) cs
/-- No two processes share their keys, no inputs have met, and no call has forged. -/
def Good (cs : List (CCall st G)) : Prop := Apart st G (keysOf G y.2.1) ∧ ¬ (gOn y cs).met ∧ ∀ a, ¬ ForgedIn a y cs

theorem wrap_eq (𝒜 : Adversary st G α) (E : Event st Pr α) : kPlay real (kem G) (wrap 𝒜) E =
    (prob (fun (y : CDraws st G) cs c => (joined real y c (joinedAfter real y cs)).1) 𝒜 fun a y cs =>
      E a _ (y.1.2.to _) (stateOf (secured y.1.1) y.1.2 (joinedAfter real y cs).2)).toReal := by
  unfold kPlay
  refine _root_.Seed.Tree.chance_joined (σ := fun _ => Shadow st G) _ (kH real) [] (fun _ d => host d.2 d.1)
    (fun _ => firstShadow) (fun _ r => r.1) (joined real) (fun y c s ks => ?_) 𝒜 (wrap 𝒜) (fun _ => ?_) _
  · exact law_ev _ (plain_host c s) ks
  · unfold wrap
    rw [lawWith_sample_seq]
    rfl

variable {real y} {c : CCall st G} {cs ys : List (CCall st G)}
theorem Good.tail (h : Good y cs) (hy : ys <:+ cs) : Good y ys :=
  ⟨h.1, fun m => h.2.1 (met_later hy m), fun a ⟨c, zs, hz, f⟩ => h.2.2 a ⟨c, zs, hz.trans hy, f⟩⟩
theorem joined_step (hn : st.n.val ≤ 128) (hl : Laws G.base) (h : Good y (c :: cs))
    (h1 : stateOf (secured y.1.1) y.1.2 (joinedAfter real y cs).2 = (gOn y cs).σ)
    (h2 : Follows (keysOf G y.2.1) y.1.2 (joinedAfter real y cs).1 (gOn y cs)) :
    (joined real y c (joinedAfter real y cs)).1 = mReply G y.2.2 real y.1.2 (gOn y cs) y.2.1 c ∧
    stateOf (secured y.1.1) y.1.2 (joinedAfter real y (c :: cs)).2 = (gOn y (c :: cs)).σ ∧
    Follows (keysOf G y.2.1) y.1.2 (joinedAfter real y (c :: cs)).1 (gOn y (c :: cs)) := by
  obtain ⟨s, e, f⟩ := host_step (real := real) (T := y.2.2) hn (keyLen hl _) h2
    (fun a g => h.2.2 a ⟨c, cs, List.suffix_rfl, g⟩) h.2.1
  have p := ev_proj (kH real y.1) (H' := kS real y.1.1 y.1.2) (stateOf (secured y.1.1) y.1.2) (fun k ks =>
    Prod.ext (answer_at (W := RW (kem G) y.1.1) ks k).symm (by cases k <;> rfl))
    (host y.2.2 y.2.1 c (joinedAfter real y cs).1) (joinedAfter real y cs).2
  rw [h1, e] at p
  obtain ⟨p1, p2⟩ := Prod.ext_iff.1 p
  obtain ⟨p0, p1⟩ := Prod.ext_iff.1 p1
  refine ⟨p0.symm, p2.symm, ?_⟩
  have : (joinedAfter real y (c :: cs)).1 = s := p1.symm
  rw [this]
  exact f
theorem joined_follows (hn : st.n.val ≤ 128) (hl : Laws G.base) (h : Good y cs) :
    stateOf (secured y.1.1) y.1.2 (joinedAfter real y cs).2 = (gOn y cs).σ ∧
    Follows (keysOf G y.2.1) y.1.2 (joinedAfter real y cs).1 (gOn y cs) := by
  induction cs with
  | nil => exact ⟨rfl, rfl, rfl, ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩,
      fun _ => ⟨_, rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => ⟨nofun, nofun, nofun⟩, fun _ h => absurd rfl h⟩
  | cons c cs ih =>
    have := ih (h.tail (List.suffix_cons _ _))
    exact (joined_step hn hl h this.1 this.2).2

theorem carries_of (code : CodeIsMachine) : Carries := by
  intro Pr α _ st G ok real 𝒜 E
  have hn : st.n.val ≤ 128 := ok.2.1.2.1
  have hl : Laws G.base := ok.2.2.1
  have ghost : ∀ (y : CDraws st G) cs, Apart st G (keysOf G y.2.1) → (worldOf y cs).ghost = gOn y cs := fun y cs h => by
    have e : (fun δ b => ran (@session.certified (G.ext (testing G y.2.2)) (setupOf y) (digArr δ) b) = some true) =
        Proof st G (keysOf G y.2.1) y.2.2 := by
      funext δ b
      rw [(code Pr st G ok y [] h).2.2]
      simp
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      show ((worldOf y cs).step c).ghost = _
      unfold World.step
      dsimp only
      rw [e, ih]
      rfl
  have same : ∀ (y : CDraws st G), Apart st G (keysOf G y.2.1) → ∀ cs c, ¬ (gOn y (c :: cs)).met →
      (worldOf y cs).reply real c = mReply G y.2.2 real y.1.2 (gOn y cs) y.2.1 c := fun y h cs c m => by
    rw [(code Pr st G ok y cs h).1 real c (by rwa [ghost y _ h]), machine, ghost y _ h]
    rfl
  set rep := fun (y : CDraws st G) cs c => (worldOf y cs).reply real c
  have play : ∀ D : α → (y : CDraws st G) → World y → Prop,
      cPlay real 𝒜 D = (prob rep 𝒜 fun a y cs => D a y (worldOf y cs)).toReal := fun D =>
    _root_.Seed.Tree.chance_list _ _ _
  rw [play, play, wrap_eq]
  refine (_root_.Seed.Tree.close_along (good := Good) (fun xs y h c ys hx => ?_) (fun a xs y h => ?_) 𝒜).trans ?_
  · have h' := h.tail hx
    have := joined_follows (real := real) hn hl (h'.tail (List.suffix_cons _ _))
    exact (joined_step hn hl h' this.1 this.2).1.trans (same y h.1 ys c h'.2.1).symm
  · rw [(joined_follows hn hl h).1, onGhost, ghost y _ h.1]
  have one : ∀ a, (prob rep 𝒜 fun _ y cs => Hit (Apart st G (keysOf G y.2.1)) a y cs).toReal ≤
      (sig G a.isRight).euf (toEuf real a 𝒜) := fun a => by
    let e : Key × CDraws st G ≃ CDraws st G × Key :=
      ⟨fun u => (seeded a u, u.2.2.1 a), fun v => (v.1.2.1 a, v.1.1, Function.update v.1.2.1 a v.2, v.1.2.2),
        fun u => by simp, fun v => by simp [seeded]⟩
    rw [euf_eq, ← _root_.Seed.Tree.prob_comp e]
    exact ENNReal.toReal_mono (prob_ne_top _ _ _) (_root_.Seed.Tree.prob_le_of_equiv (Equiv.refl _) _ _ 𝒜 _ _
      fun u => forged_le 𝒜 (same (seeded a u)))
  have sum := (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => prob_ne_top _ _ _)
    (_root_.Seed.Tree.prob_exists_le rep 𝒜 univ fun (a : Pr ⊕ Party) _ y cs =>
      Hit (Apart st G (keysOf G y.2.1)) a y cs)).trans
    ((ENNReal.toReal_sum fun _ _ => prob_ne_top _ _ _).trans_le (sum_le_sum fun a _ => one a))
  have col := (prob_share rep 𝒜 _).trans_le (meet_le (Ω := CDraws st G) (P := Party)
    (((Equiv.refl _).prodCongr (.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
      fun s => ((sig G false).keygen s).1)
  unfold forge
  refine le_trans (ENNReal.toReal_mono (prob_ne_top _ _ _) (prob_mono _ _ fun a y cs h => ?_))
    ((toReal_or ..).trans (add_le_add ((toReal_or ..).trans (add_le_add sum col)) le_rfl))
  by_cases ap : Apart st G (keysOf G y.2.1)
  · by_cases m : (gOn y cs).met
    · exact .inr ⟨by rwa [ghost y _ ap], ap⟩
    · exact .inl (.inl (by_contra fun n => h ⟨ap, m, fun a f => n ⟨a, mem_univ _, ap, m, f⟩⟩))
  · exact .inl (.inr fun i => ap fun π ρ u h1 h2 =>
      i ((joinKey_some (keyLen hl _) h1).trans (joinKey_some (keyLen hl _) h2).symm))

end Refine.Seed.SessionTop.Proof.Wrap

theorem Refine.Seed.SessionTop.Proof.carries : Refine.Seed.SessionTop.Carries :=
  Refine.Seed.SessionTop.Proof.Wrap.carries_of Refine.Seed.SessionTop.Proof.code_is_machine
