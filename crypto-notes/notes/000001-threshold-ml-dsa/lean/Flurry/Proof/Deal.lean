import Flurry.Proof.DealOnce
import Common.MLDSA
import Common.Prog
import Common.Dist
import Common.Oracle
import Common.HintMlwe.Proof.Sample
import Common.Tools.Mean
import Common.Basic
import Common.Laws
/-! # Dealing, from Keeping and Deals -/
noncomputable section
open Common
namespace Flurry.Deal
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {m : Mem G}

abbrev drawn (G : Setting) := route (V := Plain G) IsDeal plainLaw
/-- copying, with the streams at honest parties drawn. -/
def drawing (A : Mat) : MidCode G := { dealing A with
  offer := fun m grp i => do
    let x ← up (sample G.piece); let sent ← shut m (.piece grp i) x (ofPlain (image A x))
    let u ← each G.N fun j => if j ∈ G.C then byPair m i j (.deal grp i j sent.1) else up (sample (unif Share))
    modify fun K => { K with points := update K.points m.next fun j => u j - line G.C j • modq x.1 }
    pure (sent, padded G.T i (modq x.1) u) }
theorem via_same {p : MidAct G α} {n} (h : ∀ K0, Holds NoDeal (Grown K0 n) p) : p.via (drawn G) = p :=
  funext fun s => Walks.via (mark := IsDeal) ((h s).run s (.refl ..))
theorem via_stream (grp i j d) (F : List Dig) : Act.via (drawn G) (if j ∈ G.C ∨ d ∉ F then byPair m i j (.deal grp i j d)
    else up (sample (unif Share)) : MidAct G Share) =
    if j ∈ G.C then byPair m i j (.deal grp i j d) else up (sample (unif Share)) := by
  by_cases hj : j ∈ G.C
  · rw [if_pos (.inl hj), if_pos hj]; exact via_same (n := 0) fun _ => holds_byPair (.inl hj)
  · rw [if_neg hj]
    split_ifs
    · funext s
      show Prog.via (drawn G) ((byPair m i j (.deal grp i j d) : MidAct G Share).run s) =
        (up (sample (unif Share)) : MidAct G Share).run s
      simp only [byPair, if_neg hj, up_run, own, via_map, via_call]
      rw [drawn, route, if_pos ⟨_, _, _, _, _, _, rfl⟩]; rfl
    · rfl
theorem via_offer (A : Mat) (grp i) : ((copying A).offer m grp i).via (drawn G) = (drawing A).offer m grp i := by
  have he := morph_via (σ := Mid G) (drawn G)
  refine (congrArg _ (copying_offer A grp i)).trans ((he.bind ..).trans (congrArg (up (sample G.piece) >>= ·) (funext fun x => ?_)))
  funext K
  refine congrFun ((he.bind _ _ (shut m (.piece grp i) x (ofPlain (image A x))) _).trans ?_) K
  rw [via_same fun _ => holds_shut ..]
  refine congrArg _ (funext fun sent => (he.bind ..).trans ?_)
  rw [he.each]
  simp only [via_stream]; rfl
theorem code_ext {σ Q : Type} {R : Q → Type} {c c' : Code G σ R} (h1 : c.g = c'.g) (h2 : c.h = c'.h) (h3 : c.note = c'.note)
    (h4 : c.offer = c'.offer) (h5 : c.open = c'.open) (h6 : c.keep = c'.keep) (h7 : c.enter = c'.enter)
    (h8 : c.commit = c'.commit) (h9 : c.reveal = c'.reveal) (h10 : c.answer = c'.answer) (h11 : c.give = c'.give)
    (h12 : c.take = c'.take) : c = c' := by cases c; cases c'; congr
theorem via_copying (A : Mat) : (copying (G := G) A).via (drawn G) = drawing A :=
  have h m K := parts_dealing (G := G) m K A
  code_ext (funext₂ fun x _ => Walks.via (mark := IsDeal) (walks_h x)) (funext₂ fun y _ => Walks.via (mark := IsDeal) (walks_f y))
    rfl (funext₃ fun _ grp i => via_offer A grp i) (funext₃ fun m o k => via_same fun K => (h m K).open o k)
    (funext₃ fun m κ k => funext₃ fun r w s => via_same fun K => (h m K).keep κ k r w s)
    (funext₃ fun m κ k => funext₃ fun r w s => funext fun v => via_same fun K => (h m K).enter κ k r w s v)
    (funext₂ fun m k => via_same fun K => (h m K).commit k)
    (funext₃ fun m τ k => funext₂ fun a ct => via_same fun K => (h m K).reveal τ k a ct)
    (funext₃ fun m τ k => funext₃ fun a ct w => funext₂ fun e b => via_same fun K => (h m K).answer τ k a ct w e b)
    (funext₃ fun m k j => funext fun x => via_same fun K => (h m K).give k j x)
    (funext₃ fun m k j => funext₂ fun x tag => via_same fun K => (h m K).take k j x tag)
theorem draws (E : Event G) (𝒜 : Attacker G) : safe copying E 𝒜 = safe drawing E 𝒜 := by
  unfold safe mid chance
  rw [once_eq (ν := plainLaw) (T' := fun _ => none) (once_game _ _ 𝒜) (fun _ _ _ => rfl) fun _ _ => rfl, ← game_via]
  simp only [guard_via, via_copying]

/-! ## The shift -/
variable {g : Oracle G}
theorem mean_streams (grp i d) (f : (Party G → Share) → MidAct G α) (s : Mid G) (F) :
    mean (Common.fixed g (((each G.N fun j => if j ∈ G.C then byPair m i j (.deal grp i j d) else up (sample (unif Share)) :
      MidAct G _) >>= f).run s)) F = mean (unif (Party G → Share)) fun v =>
        mean (Common.fixed g ((f (streams G.C (streamsAt g m grp i d) v)).run s)) F := by
  rw [act_run_bind, fx_bind, each_law (μ := fun j => (unif Share).map fun v => if j ∈ G.C then streamsAt g m grp i d j else v),
    each_map, HintMlwe.each_unif, mean_bind, mean_map, mean_map]
  · rfl
  intro j
  by_cases hj : j ∈ G.C
  · simp only [if_pos hj]
    rw [fixed_stream, show (fun _ : Share => streamsAt g m grp i d j) = const _ (streamsAt g m grp i d j) from rfl,
      PMF.map_const, PMF.pure_map]
  · simp only [if_neg hj, up_run, fx_map, fx_sample]
    rw [PMF.map_comp]; rfl
theorem drawing_offer (A : Mat) (grp i) : (guard (drawing A)).offer m grp i = (up (sample G.piece) >>= fun x =>
    shut m (.piece grp i) x (ofPlain (image A x)) >>= fun sent => each G.N (fun j =>
      if j ∈ G.C then byPair m i j (.deal grp i j sent.1) else up (sample (unif Share))) >>= fun u =>
      modify (fun K => { K with points := update K.points m.next fun j => u j - line G.C j • modq x.1 }) >>= fun _ =>
      pure (sent, padded G.T i (modq x.1) u)) := rfl
theorem dealing_offer (A : Mat) (grp i) : (guard (dealing A)).offer m grp i = (up (sample G.piece) >>= fun x =>
    shut m (.piece grp i) x (ofPlain (image A x)) >>= fun sent => each G.N (fun j =>
      if j ∈ G.C then byPair m i j (.deal grp i j sent.1) else up (sample (unif Share))) >>= fun u =>
      modify (fun K => { K with points := update K.points m.next u }) >>= fun _ => pure (sent, padded G.T i 0 u)) := by
  show (up (sample G.piece) >>= fun x => shut m (.piece grp i) x (ofPlain (image A x)) >>= fun sent =>
    pointsOf m grp i sent.1 >>= fun u => pure (sent, padded G.T i 0 u) : MidAct G _) = _
  simp only [pointsOf, LawfulMonad.bind_assoc, pure_bind]
theorem mean_offer (hD : Deals) (hG : #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q) (A : Mat) (grp i) (s : Mid G) (F) :
    mean (Common.fixed g (((guard (drawing A)).offer m grp i).run s)) F =
      mean (Common.fixed g (((guard (dealing A)).offer m grp i).run s)) F := by
  rw [drawing_offer, dealing_offer, mean_draw, mean_draw]
  refine mean_congr _ fun x _ => ?_
  rw [mean_shut, mean_shut]
  refine mean_congr _ fun sd _ => ?_
  generalize cellOf g (.piece grp i) sd = o
  generalize shutTo m (.piece grp i) x sd o.1 s = K
  generalize ofPlain (image A x) + o.2 = w
  simp only [mean_streams, mean_end]
  have e := congrArg (mean · fun r : (Party G → Share) × (Party G → Share) => F (some ((o.1, w), r.1),
    { K with points := update K.points m.next fun j => r.2 j - line G.C j • modq x.1 }))
    (hD G.N G.T G.C hG.2.2 hG.1 hG.2.1 i (modq x.1) (streamsAt g m grp i o.1))
  simp only [PMF.monad_map_eq_map, mean_map, add_sub_cancel_right] at e
  exact e
theorem ale_same {Pre : Mid G → Mid G → Prop} {p p' : MidAct G α} {Bad} (e : p = p') (pre : ∀ s t, Pre s t → s = t) :
    ALe g g Pre p p' (fun _ s t => s = t) Bad := fun s t h F F' _ hF => by
  obtain rfl := pre s t h
  exact e ▸ mean_mono _ fun r _ => hF _ _ _ rfl
theorem shifts (hD : Deals) (hG : #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q) (E : Event G) (𝒜 : Attacker G) :
    safe drawing E 𝒜 ≤ safe dealing E 𝒜 := by
  refine game_le 𝒜 fun g A rho => worth_rel (I := fun _ => True) (S := fun _ s t => s = t) (B := fun _ _ => False) sees_true
    (fun m _ => ?_) (fun _ _ _ _ _ => trivial) (fun _ _ b => b.elim) (fun _ _ _ _ b => b) (fun _ _ _ _ _ b => b.elim)
    (by rintro f ok x m s _ _ rfl h; exact h) _ _ _ ⟨rfl, trivial, rfl⟩
  exact {
    h := by rintro x s _ rfl; rfl
    f := by rintro x s _ rfl; rfl
    note := by rintro y d s _ rfl; rfl
    name := fun _ _ _ _ h => h
    vouch := fun _ _ _ _ _ _ _ _ _ h => h
    taken := fun _ _ _ _ _ _ _ _ _ h => h
    offer := fun grp i _ => by
      rintro s _ rfl F F' _ hF
      exact (mean_offer hD hG A grp i s F).trans_le (mean_mono _ fun r _ => hF _ _ _ rfl)
    «open» := fun _ _ _ _ _ _ _ => ale_same rfl fun _ _ h => h.1
    agree := fun _ _ _ _ _ => ale_same rfl fun _ _ h => h
    check := fun _ _ _ _ _ _ _ => ale_same (by unfold Code.checks; rfl) fun _ _ h => h
    keep := fun _ _ _ _ _ _ _ _ => ale_same rfl fun _ _ h => h.1
    commit := fun _ _ _ => ale_same rfl fun _ _ h => h
    reveal := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ale_same rfl fun _ _ h => h.1
    answer := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ale_same rfl fun _ _ h => h.1
    enter := fun _ _ _ _ _ _ _ _ _ _ => ale_same rfl fun _ _ h => h.1
    give := fun _ _ _ _ _ _ _ _ => ale_same rfl fun _ _ h => h
    take := fun _ _ _ _ _ _ _ _ => ale_same (by unfold Code.takes; rfl) fun _ _ h => h }
end Deal
theorem dealing_of (hK : Keeping) (hD : Deals) : Dealing := fun _ E 𝒜 hG hP =>
  (Deal.copies hK E 𝒜 hG.1 hP).trans ((Deal.draws E 𝒜).trans_le (Deal.shifts hD hG E 𝒜))
/-- Dealing, from Keeping alone. -/
theorem dealing_holds (hK : Keeping) : Dealing := dealing_of hK deals
end Flurry
