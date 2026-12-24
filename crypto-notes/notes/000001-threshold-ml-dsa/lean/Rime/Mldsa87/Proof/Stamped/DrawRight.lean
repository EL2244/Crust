import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.Stamped.Eval
import Rime.Mldsa87.Proof.Stamped.Plan
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
attribute [local irreducible] accept narrow cells
abbrev Tbl (ρ : Row) (W : World ρ.n) := (z : Low ρ W) → z.Ans
variable {ρ : Row} {W : World ρ.n} {α β : Type} (t : Tbl ρ W)
def Tbl.f : Bytes → Out := fun y => t (.f y)
abbrev KL (ρ : Row) (W : World ρ.n) := KS ρ W (Low.Ans (ρ := ρ) (W := W))
theorem bind_congr {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
def Er (q : KL ρ W α) (P : PMF α) : Prop := ∀ K, (fixed t (q K)).map Prod.fst = P
variable {t}
theorem er_pure (a : α) : Er t (pure a) (.pure a) := fun _ => PMF.pure_map _ _
theorem er_bind {q : KL ρ W α} {f : α → KL ρ W β} {P : PMF α} {Q : α → PMF β} (h : Er t q P) (h' : ∀ a, Er t (f a) (Q a)) :
    Er t (q >>= f) (P.bind Q) := fun K => by
  show (fixed t (q K >>= fun r : α × Kept ρ W => f r.1 r.2)).map _ = _
  rw [fixed_bind, PMF.map_bind, ← h K, PMF.bind_map]
  exact congrArg _ (funext fun r => h' r.1 r.2)
theorem er_det {q : KL ρ W α} {f : α → KL ρ W β} {a : α} {Q : PMF β} (h : Er t q (.pure a)) (h' : Er t (f a) Q) :
    Er t (q >>= f) Q := fun K => by
  show (fixed t (q K >>= fun r : α × Kept ρ W => f r.1 r.2)).map _ = _
  rw [fixed_bind, PMF.map_bind, ← PMF.bind_const (fixed t (q K)) Q]
  refine bind_congr fun r hr => ?_
  have : r.1 ∈ ((fixed t (q K)).map Prod.fst).support := (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  rw [h K, PMF.mem_support_pure_iff] at this
  rw [this]; exact h' r.2
theorem er_get {f : Kept ρ W → KL ρ W β} {Q : PMF β} (h : ∀ K, Er t (f K) Q) : Er t (get >>= f) Q := fun K => h K K
theorem er_look (x : Pt ρ W) : Er t (look early x) (.pure (t (.s x))) := fun K => by
  simp only [look, early, fixed_map, call, fixed, PMF.pure_map]
theorem er_onF {p : P α} (h : NoDraw p) : Er t (onF early p) (.pure (eval t.f p)) := by
  induction p with
  | ret a => exact er_pure a
  | draw p k ih => exact h.elim
  | ask y k ih => exact fun K => ih (t.f y) (h _) (K.note (.f y) (B.take 64 (t.f y)))
theorem er_up (p : L ρ W α) : Er t (up p) (fixed t p) := fun K => by
  simp only [up, fixed_map, PMF.map_comp]; exact PMF.map_id _
theorem er_modify (f : Kept ρ W → Kept ρ W) : Er t (modify f) (.pure ()) := fun _ => PMF.pure_map _ _
theorem er_each : ∀ {n : ℕ} {q : Fin n → KL ρ W α} {v : Fin n → α}, (∀ j, Er t (q j) (.pure (v j))) → Er t (each n q) (.pure v)
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; exact er_pure _
  | _ + 1, _, v, h => er_det (h 0) (er_det (er_each fun j => h j.succ) (by
      rw [show Fin.cons (v 0) (fun j => v j.succ) = v from Fin.cons_self_tail v]; exact er_pure v))

variable (t) (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key)
def offerR : PMF Dig := (unif Seed).map fun r => t (.s (.handle r))
def innerAt (S : SignerSet (Gs ρ W)) (lab : Dig) : Vec 7 Fq := ∑ j,
  let m := if j ∈ S.1.erase i ∧ j ∉ W.C then t (.mk (min i j) (max i j) lab) else 0
  if i < j then m else -m
def shareAt (a : Tok ρ W) (X : Dig) (u : Fin 64 → B 8) (j : Fin ρ.K) (d : Digits ρ) (c : Challenge) : Option (Vec 7 Fq) :=
  let N := shareOf E i a.S; let lab := t (.s (.mask X j))
  if accept ρ.Z ρ.L ρ.lnMZ c N (a.body.x j) u then some (bare a.body j d c N + outer i k a.S lab + innerAt t i a.S lab) else none
def padsR (S : SignerSet (Gs ρ W)) (c : Batch ρ) (sd : Fin ρ.n → Seed) (j : Fin ρ.n) : Dig × Dig :=
  if j ∈ S.1 then t (.s (.commit G.gid j (sd j))) else (c.cms j, 0)
def muR (msg : Bytes) : Dig := eval t.f (Stamped.muOf call G.pk msg)
def picksR (total : Wh ρ) (D mu : Dig) (d : Fin ρ.K → Digits ρ) : Fin ρ.K → Option Pick :=
  picksAt t.f G.A total mu d fun j => t (.s (.offset D mu j))
def sharesAt (a : Tok ρ W) (ct : Dig) (d : Fin ρ.K → Digits ρ) (p : Fin ρ.K → Option Pick) (u : Fin ρ.K → Fin 64 → B 8)
    (j : Fin ρ.K) : Option (Vec 7 Fq) := (p j).elim none fun x => shareAt t i E k a (t (.s (.challenges ct (cts p)))) (u j) j (d j) x.c
def answersR (a : Tok ρ W) (total : Wh ρ) (D mu ct : Dig) (d : Fin ρ.K → Digits ρ) :
    PMF ((Fin ρ.K → Option Pick) × (Fin ρ.K → Option (Vec 7 Fq))) :=
  (unif (Fin ρ.K → Fin 64 → B 8)).map fun u => (picksR t G total D mu d, sharesAt t i E k a ct d (picksR t G total D mu d) u)
abbrev Result (x : Req ρ W) := Option x.Rep × Link ρ W × List (Note (Gs ρ W))
def stepR (room : Room) (n : ℕ) : (x : Req ρ W) → Link ρ W → PMF (Result x)
  | .offer, s => if room.offer then (offerR t).map fun u => (some u, { s with offer := u }, [.offer]) else .pure (none, s, [])
  | .commit u _ S, s => if h : n < W.qC ∧ s.offer = some u ∧ i ∈ S.1 ∧ room.offer ∧ room.commit then
      (Box.bodyLaw ρ).bind fun o => o.elim (.pure (none, { s with offer := none }, [.commit])) fun b => (unif Seed).bind fun sd =>
        (offerR t).map fun u' => let v := t (.s (.commit G.gid i sd))
          (some (v.1, shown G.A b, u'), ⟨u', some (⟨⟨n, h.1⟩, u, S, b, sd, v.1, v.2⟩, none)⟩, [.offer, .commit])
    else .pure (none, s, [])
  | .bind u cms total, s => .pure <| match s.other with
    | some (a, none) => if a.u = u then
        if cms i = a.cm then (some a.sd, { s with other := some (a, some ⟨cms, total⟩) }, [])
        else (none, { s with other := none }, [])
      else (none, s, [])
    | _ => (none, s, [])
  | .sign u sd ctr ctx M, s => match s.other with
    | some (a, some c) => if a.u = u ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most then
        if ∀ j, (padsR t G a.S c sd j).1 = c.cms j then
          let D := t (.s (.stamp G.gid a.S (c.cms ·) c.total fun j => (padsR t G a.S c sd j).2))
          let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
          let mu := muR t G msg; let ct := t (.s (.session D mu))
          if low ρ.wb ct then
            let d := fun j => t (.s (.digits D mu j))
            if narrow d ∧ room.bind ct then (Box.abortLaw ρ).bind fun ab =>
              if ab then .pure (some fun _ => none, { s with other := none }, []) else
                (answersR t G i E k a c.total D mu ct d).bind fun r =>
                  .pure (some r.2, { s with other := none }, [.bind a.S ct msg, .answer ct (given r.1 r.2)])
            else .pure (none, { s with other := none }, [])
          else .pure (none, { s with other := none }, [])
        else .pure (none, { s with other := none }, [])
      else .pure (none, s, [])
    | _ => .pure (none, s, [])
variable {t}
theorem er_sample (p : PMF α) : Er t (up (sample p)) p := fun K => (er_up (sample p) K).trans (PMF.bind_pure p)
theorem er_offer : Er t (offer early) (offerR t) := er_bind (er_sample (unif Seed)) fun r => er_look (.handle r)
theorem er_inner (S : SignerSet (Gs ρ W)) (a lab v) : Er t (inner i S a lab v) (.pure (v + innerAt t i S lab)) := fun K => by
  have : NoDraw (each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then call (Low.mk (min i j) (max i j) lab) else pure 0 : L ρ W _) :=
    noDraw_each fun j => by split_ifs; exacts [noDraw_call _, trivial]
  simp only [inner, fixed_map, fixed_eval t this, PMF.pure_map, eval_each, innerAt, apply_ite (eval t), eval_call, eval_pure]
theorem er_share (a ct X u j d c) : Er t (share early i E k a ct X u j d c) (.pure (shareAt t i E k a X u j d c)) := by
  unfold share shareAt
  dsimp only
  split_ifs
  · refine er_det (er_look _) ?_
    rw [map_eq_pure_bind]
    exact er_det (er_inner i _ (ct, j) _ _) (er_pure _)
  · exact er_pure _
theorem er_answers (a total D mu ct d) : Er t (answers early G i E k a total D mu ct d) (answersR t G i E k a total D mu ct d) := by
  unfold answers answersR
  refine er_det (er_each fun j => er_look _) (er_det (er_onF (noDraw_picks noDraw_call ..)) ?_)
  rw [eval_picks]
  show Er t (look early (.challenges ct (cts (picksR t G total D mu d))) >>= fun X => up (sample (unif (Fin ρ.K → Fin 64 → B 8))) >>= fun u =>
    (each ρ.K fun j => (picksR t G total D mu d j).elim (pure none) fun x => share early i E k a ct X (u j) j (d j) x.c) >>= fun z =>
      pure (picksR t G total D mu d, z)) _
  generalize picksR t G total D mu d = p
  refine er_det (er_look _) ?_
  rw [PMF.map]
  refine er_bind (er_sample _) fun u => er_det (a := sharesAt t i E k a ct d p u) (er_each fun j => ?_) (er_pure _)
  unfold sharesAt
  cases p j with
  | none => exact er_pure _
  | some x => exact er_share i E k a ct _ (u j) j (d j) x.c
theorem er_ite {c : Prop} {d : Decidable c} {q q' : KL ρ W α} {P P' : PMF α} (h : Er t q P) (h' : Er t q' P') :
    Er t (@ite _ c d q q') (@ite _ c d P P') := by split_ifs; exacts [h, h']
theorem er_step (room : Room) (n : ℕ) (x : Req ρ W) (s : Link ρ W) :
    Er t (step early G i E k room n x s) (stepR t G i E k room n x s) := by
  cases x with
  | offer => exact er_ite (er_bind er_offer fun _ => er_pure _) (er_pure _)
  | commit u salt S =>
    simp only [step, stepR]; split_ifs
    · refine er_bind (er_sample _) fun o => ?_
      cases o with
      | none => exact er_pure _
      | some b =>
        refine fun K => (er_bind (er_up _) (fun v => er_det (er_modify _) (er_bind er_offer fun _ => er_pure _)) K).trans ?_
        exact PMF.bind_bind ..|>.trans (congrArg _ (funext fun sd => PMF.pure_bind ..))
    · exact er_pure _
  | bind u cms total =>
    rcases s with ⟨o, _ | ⟨a, _ | c⟩⟩ <;> simp only [step, stepR]
    · exact er_pure _
    · split_ifs
      · exact er_det (er_pure ()) (er_get fun _ => er_det (er_up (pure (a.sd, a.pad))) (er_det (er_modify _) (er_pure _)))
      · exact er_pure _
      · exact er_pure _
    · exact er_pure _
  | sign u sd ctr ctx M =>
    rcases s with ⟨o, _ | ⟨a, _ | c⟩⟩ <;> simp only [step, stepR]
    · exact er_pure _
    · exact er_pure _
    · refine er_ite (er_det (a := padsR t G a.S c sd) (er_each fun j => ?_) (er_ite ?_ (er_pure _))) (er_pure _)
      · unfold padsR; split_ifs; exacts [er_look _, er_pure _]
      refine er_det (er_look _) (er_det (er_onF (noDraw_muOf noDraw_call _ _)) (er_det (er_look _) (er_det (er_modify _) ?_)))
      refine er_ite (er_det (er_each fun j => er_look _) (er_ite ?_ (er_pure _))) (er_pure _)
      exact er_bind (er_sample _) fun ab => er_ite (er_pure _) (er_bind (er_answers G i E k a _ _ _ _ _) fun _ => er_pure _)
end Rime.Mldsa87.Share.Draw
