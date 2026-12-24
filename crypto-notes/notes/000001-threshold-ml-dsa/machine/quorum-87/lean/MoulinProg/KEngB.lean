import MoulinProg.KEngA
import MoulinProg.KStepB
import MoulinProg.KStepG
/-! Form, messages and outputs, and the steps before the check for all completions. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
variable {R : Par} {i : Place} {o : Ops} {v : View} {key : E2E.Vec} {k : Key} {hd px a ks d inp ix res : Vec} {tr : List Reply}
  {y : Got} {rc t r : Nat} {c : Common} {ok : Place → Bool} {cs : List Common}

theorem form_late (up : ¬ R.pk) (h : R.kind ≠ .batch) (L : Located (runPlan R i r rc) y inp ix) (e1 : c.sum = y.1.x.com.sum)
    (e2 : c.ents = y.1.x.com.ents) {g : Bytes → Word} (e3 : c.word = match y.1.x.com.word with | .salt b => g b | w => w) :
    R.Form i r ⟨c, { y.1.x.prv with ok := ok }⟩ := by
  obtain ⟨f1, -, f2, -, f3, -⟩ := L.fits
  have w : wordPlan R r = (0, 0) := if_pos h
  have w' : c.word = .none := by
    rw [e3]
    have f : wordForm y.1.x.com.word (0, 0) := w ▸ f2
    revert f
    cases y.1.x.com.word <;> simp [wordForm, Prod.ext_iff]
  unfold Par.Form
  rw [if_neg up]
  refine ⟨e1 ▸ f1, ?_, fun l hl j hj => ?_, fun h0 j => ⟨fun s => ?_, fun s => ?_⟩⟩
  · show R.WordOk r c.word
    rw [w']
    exact fun e => h e.1
  · have := (f3 j).1
    simp only [runPlan, hl, on, if_pos hj] at this
    exact e2 ▸ this
  · have := (f3 j).2.1
    simp only [runPlan, piecePlan, if_pos (And.intro h0 (And.intro up s))] at this
    simpa using this
  · have := (f3 j).2.2.1
    simp only [runPlan, piecePlan, if_pos (And.intro h0 (And.intro up s))] at this
    simpa using this
theorem _root_.Threshold.Moulin.Val.KB.esend (kb : KB R) : R.send v key i tr = R.sendKB v i tr := by unfold Par.send; rw [if_neg kb.ene, if_neg kb.eup]
theorem _root_.Threshold.Moulin.Val.KB.etest (kb : KB R) : R.test cs c = R.testKB cs c := by unfold Par.test; rw [if_neg kb.ene, if_neg kb.eup]
theorem _root_.Threshold.Moulin.Val.KB.estop (kb : KB R) : R.stop i = R.k + 7 ∧ R.keeps i := by
  unfold Par.stop Par.keeps
  rw [if_neg kb.ene, if_neg fun e => kb.eup e.1]
  exact ⟨rfl, .inl kb.ene, fun e => kb.eup e.1⟩
theorem _root_.Threshold.Moulin.Val.KB.ek_eq (kb : KB R) (ok : R.Ok) : R.kind = .keygen ∧ kindOf R = 1 ∧ R.k = 15 :=
  have g := kb.key ok
  ⟨g, by unfold kindOf; rw [g], (lensK g ok).2⟩
theorem seeds_late (h : R.k ≤ tr.length) (h' : 1 ≤ R.k) : (R.sendKB v i tr).seeds = [] := by
  unfold Par.sendKB
  simp only [if_neg (show ¬ tr.length = 0 by omega), if_neg (show ¬ tr.length < R.k by omega)]
  repeat' split
  all_goals rfl
theorem Wrote.plain {m : Msg} {x mx : Nat} {l : List Bytes} (e : m.seeds = []) (h : Wrote m [] x mx hd a res) :
    Wrote { m with seeds := [] } (if m.seeds = [] then [] else l) x mx hd a res := by
  rw [if_pos e]
  exact ⟨h.text, h.sent, h.res, h.short⟩
theorem wrote_of {m : Msg} {keys : List Bytes} {x e mx : Nat} (z : Has a (word hd 288 + x) (List.replicate 64 0))
    (h : Text a (word hd 288 + x + 64) e (keys.flatten ++ encM (m, []))) (n : m.ent = .nil) (h1 : res.size = 4)
    (h2 : rd res 1 = e - (word hd 288 + x)) (h3 : rd res 2 = 0) (h4 : rd res 3 = 0) (h5 : e ≤ word hd 288 + x + mx + 4096) :
    Wrote m keys x mx hd a res := by
  have l : (plain (m, []) keys).length = 64 + (keys.flatten ++ encM (m, [])).length := by
    simp only [plain, List.length_append, List.length_replicate]; omega
  have b : body m.ent = [] := by rw [n]; rfl
  have := h.2
  refine ⟨?_, ?_, ⟨h1, by omega, by rw [h3, n]; rfl, by rw [h4, n]; rfl⟩, by omega⟩
  · unfold plain
    rw [List.append_assoc, Has.append, List.length_replicate]
    exact ⟨z, h.1⟩
  · rw [b]
    exact ⟨⟨Nat.zero_le _, rfl⟩, Nat.zero_le _⟩
theorem has_zeros {s : Nat} (h : s + 64 ≤ a.size) : Has (splice a s (Lang.zeros 64)) s (List.replicate 64 0) := by
  have := Has.splice (a := a) (o := s) (b := Lang.zeros 64) (by rw [size_zeros]; exact h)
  rwa [toList_zeros] at this
theorem logK_of {s : Val → FP} {u : Val → Fq} {mx : Nat} (kb : KB R) (h : HdrK R i hd px a) (S : Shares R i s u a) (G : i ∈ R.D → LogTo R cs s R.k a) :
    LogK R i (offK R) s u (R.log cs) hd px a := by
  have c := lay R; have w := h.words
  have e : oE R = oC R + chkSec R.M2 := by unfold oE; rw [if_neg kb.ene]
  have p := (places_small kb.eup h.ok h.toParams).2.2.2.2.2.2.2 kb.ene
  have r0 : R.recv false = R.D := by unfold Par.recv; rw [if_neg kb.ene]; rfl
  have r1 : i ∈ R.recv true := by unfold Par.recv; rw [if_neg kb.ene, if_pos rfl, ← p.2]; exact h.me
  have c0 : R.cntP false = R.c1 := by unfold Par.cntP; rw [if_neg kb.ene]; rfl
  have c1 : R.cntP true = R.nP + 12 := by unfold Par.cntP; rw [if_neg kb.ene]; rfl
  have c2 : R.cntQ false = 32 := by unfold Par.cntQ; rw [if_neg kb.ene]; rfl
  have c3 : R.cntQ true = R.nq + 32 := by unfold Par.cntQ; rw [if_neg kb.ene]; rfl
  have c4 : prK R = nprod R - nsq R := if_neg kb.ene
  have c5 : rlK R = nrel R := if_neg kb.ene
  have c6 : pEnd R R.k = prK R ∧ rel0 R R.k = rlK R := by
    obtain ⟨e1, e2, e3, e4, -⟩ := numG (kb.key h.ok) h.ok
    rw [e1, e2, e3, e4 15 (by omega)]; exact ⟨rfl, rfl⟩
  exact {
    b := c1 ▸ (S.b r1).1
    q1 := c3 ▸ (S.b r1).2
    a := fun m => c0 ▸ (S.a (r0 ▸ m)).1
    q0 := fun m => c2 ▸ (S.a (r0 ▸ m)).2
    x := fun m => c4 ▸ c6.1 ▸ (G m).x
    y := fun m => c4 ▸ c6.1 ▸ (G m).y
    z := fun m => c5 ▸ c6.2 ▸ (G m).z
    low := by simp only [offK]; omega
    high := by simp only [offK]; omega
    room := by simp only [offK, chkPub]; omega }
theorem InvK.last {s : Strm} (kb : KB R) (hk : R.Ok) (h1 : 1 ≤ tr.length) (x : List Reply)
    (h : InvK o R i k (R.shP (kvw s) i tr) (R.shQ (kvw s) i tr) ((tr ++ x).map (·.com)) R.k px a) :
    OutAt R (R.out (kvw s) i (tr ++ x)) a ∧ Kept o R k ((tr ++ x).map (·.com)) px := by
  unfold InvK at h
  unfold Par.out
  rw [shP_more _ h1, shQ_more _ h1]
  obtain ⟨g, -, e⟩ := kb.ek_eq hk
  rw [e] at h
  rw [g]
  exact ⟨h.out (by omega), fun n => (by rw [g] at n; cases n), fun n => absurd n kb.ene⟩
theorem InvK.logs {s u} (kb : KB R) (hk : R.Ok) (h : InvK o R i k s u cs R.k px a) (m : i ∈ R.D) : LogTo R cs s R.k a :=
  InvG.log h m (Nat.le_of_eq (kb.ek_eq hk).2.2)
theorem InvK.one {s u} (kb : KB R) (h : HdrK R i hd px a) : InvK o R i k s u cs 1 px a := by
  have c := lay R; have w := h.words
  have p : pEnd R 1 = 0 := rfl
  have l : LogTo R cs s 1 a := ⟨by rw [p]; exact ⟨by omega, nofun⟩, by rw [p]; exact ⟨by omega, nofun⟩,
    (show W8 a (oZ R) 0 _ from ⟨by omega, nofun⟩), fun t => by omega⟩
  exact ⟨fun _ _ => l, fun _ t => by omega, fun _ t => by omega, fun _ t => by omega, fun t => by omega, fun _ t => by omega,
    fun _ t => by omega, fun t => by omega, fun t => by omega, fun _ t => by omega⟩

/-- After a step before the check; s is the start of the text. -/
structure Mid (o : Ops) (R : Par) (i : Place) (v : View) (key : E2E.Vec) (k : Key) (tr : List Reply) (x : Reply) (hd ks : Vec) (s r : Nat)
    (px a res : Vec) : Prop where
  hdr : HdrK R i hd px a
  zero : Has a s (List.replicate 64 0)
  res1 : res.size = 4 ∧ s + 64 ≤ rd res 1 ∧ rd res 1 < 2 ^ 41 ∧ r ≤ 2
  no : r = 0 ↔ ¬ R.Form i tr.length x
  yes : r = 2 ↔ R.Form i tr.length x ∧ R.test (tr.map (·.com)) x.com
  sh : r = 2 → Shares R i (R.shP (kvw v.s) i (tr ++ [x])) (R.shQ (kvw v.s) i (tr ++ [x])) a
  inv : r = 2 → ∀ cs, (tr ++ [x]).map (·.com) <+: cs →
    InvK o R i k (R.shP (kvw v.s) i (tr ++ [x])) (R.shQ (kvw v.s) i (tr ++ [x])) cs (tr ++ [x]).length px a
  text : r = 2 → (tr ++ [x]).length < R.k → let m := R.send v key i (tr ++ [x]); m.ent = .nil ∧
    Text a (s + 64) (rd res 1) ((if m.seeds = [] then [] else (audOf R ((tr ++ [x]).map (·.com))).map (seedAt ks)).flatten ++
      encM ({ m with seeds := [] }, [])) ∧ rd res 1 ≤ s + mxK R + 4096 ∧ rd res 1 < s + (2 ^ 25 - 2 ^ 19)
theorem Mid.of_steps {x : Reply} {s : Nat} {px' a' res' : Vec} (hh : HdrK R i hd px a) (h1 : 1 ≤ tr.length) (hs : word hd 288 ≤ s)
    (z : Has a s (List.replicate 64 0)) (S : Shares R i (R.shP v i tr) (R.shQ v i tr) a)
    (h : ∀ cs : {cs // tr.map (·.com) ++ [x.com] <+: cs}, StepOut o R i v key k tr x cs.1 hd px a ks (s + 64) r px' a' res') :
    Mid o R i v key k tr x hd ks s r px' a' res' := by
  have e : (tr ++ [x]).map (·.com) = tr.map (·.com) ++ [x.com] := by simp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h ⟨_, List.prefix_refl _⟩
  have c := lay R; have w := hh.words
  refine ⟨a1, a2.has z fun r hr => ?_, ⟨a3, a4, a5, a6⟩, a7, a8, fun t => ?_, fun t cs m => ?_, fun t l => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with e | e | e <;> subst e <;> simp only [List.length_replicate] <;> omega
  · rw [← shP_vw, ← shQ_vw, shP_more _ h1, shQ_more _ h1]
    refine S.keep (a2.agr fun r hr => ?_) (Nat.le_refl _) (Nat.le_refl _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with e | e | e <;> subst e <;> dsimp only <;> omega
  · rw [← shP_vw, ← shQ_vw]
    exact ((h ⟨cs, e ▸ m⟩).2.2.2.2.2.2.2.2 t).1
  · obtain ⟨b1, b2, b3, b4⟩ := (a9 t).2 e.symm l
    exact ⟨b1, e ▸ b2, by omega, by omega⟩
end Threshold.JPf
