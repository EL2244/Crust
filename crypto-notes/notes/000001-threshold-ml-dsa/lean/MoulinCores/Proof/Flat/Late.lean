import MoulinCores.Proof.Flat.Keeps

/-! # The signers' noise is drawn at the last entry -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts} {key : Key}

/-- The true vault, with the noise held apart. -/
def eager (N : Counts) (key : Key) (x : Ask p) (t : (Seen p × Vault p) × (Name → Pair)) :
    PMF (x.Reply × (Seen p × Vault p) × (Name → Pair)) :=
  (ruled N key x (t.1.1, t.1.2.put t.2)).map fun r => (r.1, (r.2.1, r.2.2.put 0), r.2.2.noises)
def Mid.pr (u : Mid p) : Seen p × Vault p := (u.1.1, u.1.2.put 0)
def Mid.post (u : Mid p) (a : Name) : PMF Pair := (u.2 a).map ((u.1.2.tries a).noise + ·)

theorem eager_allowed {x : Ask p} {s : Seen p} (al : s.Allows N x) (V : Vault p) (m : Name → Pair) :
    eager N key x ((s, V.put 0), m) = (Vault.answer key x (V.put m)).map fun r => (r.1, (s.note x r.1, r.2.put 0), r.2.noises) := by
  rw [eager, ruled, if_pos al, PMF.monad_map_eq_map, PMF.map_comp]; rfl
theorem mid_allowed {x : Ask p} {s : Seen p} (al : s.Allows N x) (V : Vault p) (law : Name → PMF Pair) :
    mid N key x ((s, V), law) = (midAnswer key s law x V).map fun r => (r.1, (s.note x r.1, r.2), lawAfter V law x) := if_pos al
theorem put_update_put (V : Vault p) (m : Name → Pair) (a : Name) (t t' : Try p) (h : { t with noise := 0 } = { t' with noise := 0 }) :
    ({ V.put m with tries := update (V.put m).tries a t } : Vault p).put 0 = ({ V with tries := update V.tries a t' } : Vault p).put 0 := by
  rw [Vault.put_update, Vault.put_update, Vault.put_put]
  exact congrArg (fun t => ({ V.put 0 with tries := update (V.put 0).tries a t } : Vault p)) h

theorem update_classical (m : Name → Pair) (a : Name) (v : Pair) :
    @update Name (fun _ => Pair) (fun a b => propDecidable (a = b)) m a v = update m a v := by
  congr; exact Subsingleton.elim _ _

theorem oneCell (x : Ask p) (u : Mid p) (i : u.Inv) : ∃ a f, OneCell (mid N key) (eager N key) Mid.pr Mid.post x u a f := by
  obtain ⟨⟨s, V⟩, law⟩ := u
  by_cases al : s.Allows N x
  swap
  · have e : mid N key x ((s, V), law) = pure (x.refuse, (s, V), law) := if_neg al
    refine ⟨0, _, .idle _ (fun m => ?_) fun r hr b => ?_⟩
    · rw [e, eager, ruled, if_neg (by exact al)]
      refine (PMF.pure_map _ _).trans (Eq.trans ?_ (PMF.pure_map _ _).symm)
      rfl
    · rw [e] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      rfl
  rcases x.kinds with (h | ⟨a, v, rfl⟩) | ⟨a, π, rfl⟩ | ⟨a, j, R, u, rfl⟩
  · obtain ⟨e1, -, e3⟩ := quiet_eqs (key := key) (.inl h) s law V
    refine ⟨0, _, .idle _ (fun m => ?_) fun r hr b => ?_⟩
    · rw [Mid.pr, eager_allowed al, mid_allowed al, e1, answer_put h, PMF.map_comp, PMF.map_comp]; rfl
    · rw [mid_allowed al, e1, e3, PMF.mem_support_map_iff] at hr
      obtain ⟨r, hr, rfl⟩ := hr
      exact congrArg (fun n => (law b).map (n + ·)) (congrFun (answer_noises h hr) b)
  · obtain ⟨h1, h2⟩ := i.orderly.turned a (i.orderly.settled a (i.orderly.agreed a (by rw [al.1]; simp)))
    obtain ⟨w, e, hw⟩ := i.complete a h1 h2
    let reply (h : Pair) := if (V.kits v.kit).Passes p.k v.mask then some (modq (h.1 + scale v.chal key.2.1)) else none
    have em : mid N key (.verdict a v) ((s, V), law) =
        .pure (reply (V.tries a).noise, (s.note (.verdict a v) (reply (V.tries a).noise), V), law) :=
      (mid_allowed al V law).trans (PMF.pure_map _ _)
    refine ⟨a, fun h => .pure (reply h, (s.note (.verdict a v) (reply h), V.put 0), h), fun m => ?_, ?_, fun r hr b _ => ?_⟩
    · rw [Mid.pr, eager_allowed al, PMF.pure_map, update_classical, update_eq_self]
      exact PMF.pure_map _ _
    · have : reply ((V.tries a).noise + (w, 0)) = reply (V.tries a).noise := by
        simp only [reply, Prod.fst_add, modq_add, hw, add_zero]
      rw [em, PMF.pure_bind]
      simp only [Mid.post, show law a = PMF.pure (w, 0) from e, PMF.pure_map, PMF.pure_bind, this]
      rfl
    · rw [em] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      rfl
  · let new (U : Dither) : Vault p := { V with tries := update V.tries a { plan := π, dither := U } }
    have em : mid N key (.start a π) ((s, V), law) =
        (unif Dither).map fun U => ((), (s.note (.start a π) (), new U), update law a (pure 0)) :=
      (mid_allowed al V law).trans (ext_mean fun g => by
        simp only [midAnswer, flatAnswer, Vault.answer, mean_map, mean_bind', mean_pure']; rfl)
    refine ⟨a, fun _ => (unif Dither).map fun U => ((), (s.note (.start a π) (), (new U).put 0), 0), fun m => ?_, ?_, fun r hr b c => ?_⟩
    · rw [Mid.pr, eager_allowed al]
      refine ext_mean fun g => ?_
      simp only [Vault.answer, mean_map, mean_bind', mean_pure', Vault.noises_update, put_update_put V m a _ _ rfl, update_classical]
      rfl
    · rw [PMF.bind_const, em]
      refine ext_mean fun g => ?_
      simp only [Mid.post, mean_map, mean_bind, update_self, mean_pure', new, add_zero]
      rfl
    · rw [em, PMF.mem_support_map_iff] at hr
      obtain ⟨U, -, rfl⟩ := hr
      simp only [Mid.post, new, update_of_ne c]
  · let t := V.tries a
    let ν := p.noise (t.plan.split.share (V.nonces t.plan.nonce).x j) u
    let term (y : Pair) := image key.1.2 y + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms
    let new (y : Pair) (d : Vec 6 Fq) : Vault p :=
      { V with tries := update V.tries a { t with entered := insert j t.entered, noise := y, terms := t.terms + d } }
    refine ⟨a, fun h => ν.bind fun y => (if insert j t.entered = t.plan.honest then PMF.pure (term (h + y)) else unif _).map fun d =>
      (d, (s.note (.enter a j R u) d, (new 0 d).put 0), h + y), fun m => ?_, ?_, fun r hr b c => ?_⟩
    · rw [Mid.pr, eager_allowed al]
      refine ext_mean fun g => ?_
      have e (y d) : ({ V.put m with tries := update (V.put m).tries a { (V.put m).tries a with
          entered := insert j ((V.put m).tries a).entered, noise := y, terms := ((V.put m).tries a).terms + d } } : Vault p).put 0 =
          (new 0 d).put 0 := put_update_put V m a _ _ rfl
      by_cases c : insert j t.entered = t.plan.honest
      · have c' : insert j ((V.put m).tries a).entered = ((V.put m).tries a).plan.honest := c
        simp only [Vault.answer, mean_map, mean_bind, mean_bind', mean_pure', mean_pure, if_pos c, if_pos c', Vault.noises_update, e,
          update_classical]
        rfl
      · have c' : ¬ insert j ((V.put m).tries a).entered = ((V.put m).tries a).plan.honest := c
        simp only [Vault.answer, mean_map, mean_bind, mean_bind', mean_pure', mean_pure, if_neg c, if_neg c', Vault.noises_update, e,
          update_classical]
        rfl
    · rw [mid_allowed al]
      refine ext_mean fun g => ?_
      have e (y d) : (new y d).put 0 = (new 0 d).put 0 := put_update_put V V.noises a _ _ rfl
      by_cases c : insert j t.entered = t.plan.honest
      · have c' : insert j (V.tries a).entered = (V.tries a).plan.honest := c
        simp only [Mid.post, Mid.pr, midAnswer, lawAfter, conv, mean_map, mean_bind, mean_bind', mean_pure', mean_pure, if_pos c, if_pos c',
          update_self, sub_add_cancel, add_assoc]
        simp only [← e _ _, ← add_assoc]
        refine congrArg _ (funext fun l => congrArg _ (funext fun y => ?_))
        rw [← e (t.noise + l + y - (t.plan.wrap (V.nonces t.plan.nonce).x, 0))]
      · have c' : ¬ insert j (V.tries a).entered = (V.tries a).plan.honest := c
        simp only [Mid.post, Mid.pr, midAnswer, flatAnswer, lawAfter, conv, mean_map, mean_bind, mean_bind', mean_pure', mean_pure, if_neg c,
          if_neg c', update_self, add_assoc]
        rw [mean_comm (unif _)]
        refine congrArg _ (funext fun l => ?_)
        rw [mean_comm (unif _)]
        refine congrArg _ (funext fun y => congrArg _ (funext fun d => ?_))
        rw [← e t.noise]
    · rw [mid_allowed al, PMF.mem_support_map_iff] at hr
      obtain ⟨r, hr, rfl⟩ := hr
      obtain ⟨y, e, -⟩ := enter_shape hr
      simp only [Mid.post, lawAfter, e, update_of_ne c]

/-- The result has one distribution under the true vault and under the vault that draws the noise late. -/
theorem ruled_eq_mid (ok : p.Ok) {α : Type} (D : Prog (Ask p) Ask.Reply α) :
    (lawWith (ruled N key) D ({}, {})).map (·.1) = (lawWith (mid N key) D (({}, {}), fun _ => pure 0)).map (·.1) := by
  have a := lawWith_abs (h := ruled (p := p) N key) (h' := eager N key) (fun s => ((s.1, s.2.put 0), s.2.noises)) (fun _ _ => rfl) D ({}, {})
  have b := lawWith_late_start (L := mid N key) (E := eager N key) (pr := Mid.pr) (post := Mid.post) Mid.Inv
    (fun x u i r hr => i.keeps ok x hr) oneCell D (({}, {}), fun _ => pure 0) 0 Mid.inv_start fun a =>
      (PMF.pure_map _ _).trans (congrArg _ (add_zero _))
  refine Eq.trans ?_ b
  have := congrArg (PMF.map Prod.fst) a
  rw [PMF.map_comp] at this
  exact this

end MoulinCores
