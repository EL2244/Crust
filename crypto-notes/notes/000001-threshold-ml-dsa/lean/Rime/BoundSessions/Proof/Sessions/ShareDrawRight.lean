import Rime.BoundSessions.Proof.Sessions.ShareEval
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (t : Table ρ W)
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
theorem er_look (x : Pt ρ W) : Er t (look early x) (.pure (t (.s x))) := fun K => by
  simp only [look, early, fixed_map, call, fixed, PMF.pure_map]
theorem er_onF {p : P α} (h : NoDraw p) : Er t (onF early p) (.pure (eval t.f p)) := fun K => by
  rw [fixed_onF t (fun _ => rfl) h, PMF.pure_map]
theorem er_up (p : L ρ W α) : Er t (up p) (fixed t p) := fun K => by
  simp only [up, fixed_map, PMF.map_comp]; exact PMF.map_id _
theorem er_modify (f : Kept ρ W → Kept ρ W) : Er t (modify f) (.pure ()) := fun _ => PMF.pure_map _ _
theorem er_each : ∀ {n : ℕ} {q : Fin n → KL ρ W α} {v : Fin n → α}, (∀ j, Er t (q j) (.pure (v j))) → Er t (each n q) (.pure v)
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; exact er_pure _
  | _ + 1, _, v, h => er_det (h 0) (er_det (er_each fun j => h j.succ) (by
      rw [show Fin.cons (v 0) (fun j => v j.succ) = v from Fin.cons_self_tail v]; exact er_pure v))

variable (t) (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key)
def offerR : PMF Dig := (unif Seed).map fun r => t (.s (.handle r))
def tokR (n : ℕ) (x : Fin ρ.K → Pair) (sd : Seed) : Tok ρ :=
  ⟨n, x, sd, (t (.s (.commit G.gid i sd))).1, highs G.A x + (t (.s (.commit G.gid i sd))).2⟩
def innerAt (S : SignerSet (Gs ρ W)) (lab : Dig) : Vec 5 Fq := ∑ j,
  let m := if j ∈ S.1.erase i ∧ j ∉ W.C then t (.mk (min i j) (max i j) lab) else 0
  if i < j then m else -m
def shareAt (c : Session ρ W) (a : Tok ρ) (X : Dig) (u : Fin 64 → B 8) (j : Fin ρ.K) (ch : Challenge) : Option (Vec 5 Fq) :=
  let N := shareOf E i c.S; let lab := t (.s (.mask X j))
  if accept ρ.Z ρ.L ρ.lnMZ ch N (a.x j) u then
    some (modq (a.x j).1 + scale ch ((ρ.L : Fq)⁻¹ • modq N.1) + outer i k c.S lab + innerAt t i c.S lab)
  else none
def padsR (c : Session ρ W) (sd : Fin ρ.n → Seed) (j : Fin ρ.n) : Dig × Wraps ρ :=
  if j ∈ c.S.1 then t (.s (.commit G.gid j (sd j))) else (c.commits j, 0)
def muR (msg : Bytes) : Bytes := eval t.f (digest call G.pk msg)
def picksR (c : Session ρ W) (sd : Fin ρ.n → Seed) : Fin ρ.K → Option Pick :=
  eval t.f (Masked.picks G call c (∑ j, (padsR t G c sd j).2))
def sharesAt (c : Session ρ W) (a : Tok ρ) (p : Fin ρ.K → Option Pick) (u : Fin ρ.K → Fin 64 → B 8) (j : Fin ρ.K) :
    Option (Vec 5 Fq) := (p j).elim none fun x => shareAt t i E k c a (t (.s (.challenges c.ssid (cts p)))) (u j) j x.c
abbrev Result (x : Masked.Req ρ W) := Option x.Rep × Link ρ W × List (Note (Gs ρ W))
def stepR (room : Room) (n : ℕ) : (x : Masked.Req ρ W) → Link ρ W → PMF (Result x)
  | .offer, s => if room.offer then (offerR t).map fun u => (some u, { s with offer := u }, [.offer]) else .pure (none, s, [])
  | .commit u _, s => if room.offer ∧ room.commit then
      (nonces ρ).bind fun o => o.elim (.pure (none, { s with offer := none }, [.commit])) fun x => (unif Seed).bind fun sd =>
        (offerR t).map fun u' => let a := tokR t G i n x sd
          (some (a.cm, a.sw, u'), ⟨u', some ((u, a), none)⟩, [.offer, .commit])
    else .pure (none, s, [])
  | .reveal u S cms sealed hds ctx M, s => .pure <| match s.other with
    | some (a, none) => if a.1 = u ∧ i ∈ S.1 ∧ ctx.length < 256 then
        if cms i = a.2.cm then
          let mu := muR t G (format ctx M); let ct := t (.s (.session G.gid mu S (cms ·) sealed (hds ·)))
          if room.bind ct then
            (some a.2.sd, { s with other := some ((u, a.2), some ⟨S, mu, ct, cms, sealed, hds⟩) }, [.bind S ct (format ctx M)])
          else (none, { s with other := none }, [])
        else (none, { s with other := none }, [])
      else (none, s, [])
    | _ => (none, s, [])
  | .sign u sd, s => match s.other with
    | some (a, some c) => if a.1 = u then
        if ∀ j, (padsR t G c sd j).1 = c.commits j then
          let p := picksR t G c sd
          if ∃ j, (p j).isSome then (unif (Fin ρ.K → Fin 64 → B 8)).map fun coins =>
            let z := sharesAt t i E k c a.2 p coins
            (some z, { s with other := none }, [.answer c.ssid (given p z)])
          else .pure (none, { s with other := none }, [])
        else .pure (none, { s with other := none }, [])
      else .pure (none, s, [])
    | _ => .pure (none, s, [])
variable {t}
theorem er_sample (p : PMF α) : Er t (up (sample p)) p := fun K => (er_up (sample p) K).trans (PMF.bind_pure p)
theorem er_offer : Er t (offer early) (offerR t) := er_bind (er_sample (unif Seed)) fun r => er_look (.handle r)
theorem fixed_close (n : ℕ) : fixed t (early.close G.A (G.gid, i) n) =
    (nonces ρ).bind fun o => o.elim (.pure none) fun x => (unif Seed).map fun sd => some (tokR t G i n x sd) := by
  show ((nonces ρ).bind fun o => _) = _
  refine congrArg _ (funext fun o => ?_)
  cases o <;> rfl
theorem er_inner (S : SignerSet (Gs ρ W)) (a lab v) : Er t (inner i S a lab v) (.pure (v + innerAt t i S lab)) := fun K => by
  have : NoDraw (each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then call (Low.mk (min i j) (max i j) lab) else pure 0 : L ρ W _) :=
    noDraw_each fun j => by split_ifs; exacts [noDraw_call _, trivial]
  simp only [inner, fixed_map, fixed_eval t this, PMF.pure_map, eval_each, innerAt, apply_ite (eval t), eval_call, eval_pure]
theorem er_share (c : Session ρ W) (a X u j ch) : Er t (share early i E k c a X u j ch) (.pure (shareAt t i E k c a X u j ch)) := by
  unfold share shareAt
  dsimp only
  split_ifs
  · refine er_det (er_look _) ?_
    rw [map_eq_pure_bind]
    exact er_det (er_inner i _ (c.ssid, j) _ _) (er_pure _)
  · exact er_pure _
theorem er_shares (c : Session ρ W) (a p u) : Er t (each ρ.K fun j => (p j).elim (pure none) fun x =>
    share early i E k c a (t (.s (.challenges c.ssid (cts p)))) (u j) j x.c) (.pure (sharesAt t i E k c a p u)) := er_each fun j => by
  unfold sharesAt
  cases p j with
  | none => exact er_pure _
  | some x => simp only [Option.elim_some]; exact er_share i E k c a _ (u j) j x.c
theorem er_step (room : Room) (n : ℕ) (x : Masked.Req ρ W) (s : Link ρ W) :
    Er t (step early G i E k room n x s) (stepR t G i E k room n x s) := by
  cases x with
  | offer =>
    simp only [step, stepR]; split_ifs
    · exact er_bind er_offer fun _ => er_pure _
    · exact er_pure _
  | commit u salt =>
    simp only [step, stepR]; split_ifs
    · refine fun K => (er_bind (er_up _) (Q := fun o => o.elim (.pure (none, { s with offer := none }, [.commit])) fun a =>
        (offerR t).map fun u' => (some (a.cm, a.sw, u'), ⟨u', some ((u, a), none)⟩, [.offer, .commit])) (fun o => ?_) K).trans ?_
      · cases o with
        | none => exact er_pure _
        | some a => exact er_det (er_modify _) (er_bind er_offer fun _ => er_pure _)
      · rw [fixed_close, PMF.bind_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o with
        | none => exact PMF.pure_bind _ _
        | some x => exact PMF.bind_map _ _ _
    · exact er_pure _
  | reveal u S cms sealed hds ctx M =>
    rcases s with ⟨o, _ | ⟨a, _ | c⟩⟩ <;> simp only [step, stepR]
    · exact er_pure _
    · by_cases h1 : a.1 = u ∧ i ∈ S.1 ∧ ctx.length < 256
      · by_cases h2 : cms i = a.2.cm
        · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
          refine er_det (er_onF (noDraw_digest noDraw_call _ _)) (er_det (er_look _) ?_)
          unfold muR
          split_ifs
          · exact er_det (er_up (pure a.2)) (er_det (er_modify _) (er_pure _))
          · exact er_pure _
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; exact er_pure _
      · rw [if_neg h1, if_neg h1]; exact er_pure _
    · exact er_pure _
  | sign u sd =>
    rcases s with ⟨o, _ | ⟨a, _ | c⟩⟩ <;> simp only [step, stepR]
    · exact er_pure _
    · exact er_pure _
    · by_cases h1 : a.1 = u
      · rw [if_pos h1, if_pos h1]
        refine er_det (a := padsR t G c sd) (er_each fun j => ?_) ?_
        · unfold padsR; split_ifs; exacts [er_look _, er_pure _]
        by_cases h2 : ∀ j, (padsR t G c sd j).1 = c.commits j
        · rw [if_pos h2, if_pos h2]
          refine er_det (er_modify _) (er_det (er_onF (noDraw_picks noDraw_call _ _ _)) ?_)
          unfold picksR
          generalize eval t.f (Masked.picks G call c (∑ j, (padsR t G c sd j).2)) = p
          split_ifs
          · refine er_det (er_look _) ?_
            rw [PMF.map]
            generalize unif (Fin ρ.K → Fin 64 → B 8) = μ
            refine er_bind (er_sample μ) fun coins => ?_
            refine er_det (er_shares i E k c a.2 p coins) ?_
            rw [Function.comp_apply]
            exact er_pure _
          · exact er_pure _
        · rw [if_neg h2, if_neg h2]; exact er_pure _
      · rw [if_neg h1, if_neg h1]; exact er_pure _
end Rime.BoundSessions.Share.Draw
