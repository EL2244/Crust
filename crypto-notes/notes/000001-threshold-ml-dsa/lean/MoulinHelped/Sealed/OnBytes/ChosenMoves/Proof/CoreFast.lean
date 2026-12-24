import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTalk
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (sentOn quick_first quick_spend named_at Loaded)
variable {w : Both W} {m run p k : ℕ} {i : Party G} {g : Fix G} {κ : Ring G}
theorem lefts_asked {q : X α} (h : Still q) (s : Mid G) : runs g true true true true i (old κ (q.via (want <| .ora ·))) s = (Hop.eval (ora g) q, s) := by
  induction q with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask x k ih => exact (runs_bind g true true true true i s (wish (.old κ (.ora x))) _).trans (ih _ ⟨h.1 _⟩)
theorem rights_asked {q : X α} (h : Still q) (B : Books W) (t n σ) : rights g ((old κ (q.via (want <| .ora ·))).via (B.mock i t n)) σ = .pure (Hop.eval (ora g) q, σ) := by
  induction q with
  | ret a => exact rights_pure ..
  | draw q k ih => exact h.1.elim
  | ask x k ih => exact (rights_then (p := deed (.ora x)) _ (rights_oracle ..)).trans (ih _ ⟨h.1 _⟩)
theorem lefts_padded (a : Proc G) (b v f next) (s : Mid G) : let out := does g true true true true i (.old κ (.padded v a.t.signers (sizeOf a.t (attemptsOf b) f.step)
      (f.step matches .accept _) (f.body (additiveShares b.transcript.task i b.own)).sum)) s
    runs g true true true true i (old κ (a.padded i k b v f next)) s = (some (.summed out.1, sentOn a i k b v f next), out.2) := by
  intro out; rw [Proc.padded, old_bind, runs_bind, old_want, runs_wish]; rfl
theorem rights_padded (a : Proc G) (b v f next) (B : Books W) (t n σ) :
    rights g ((old κ (a.padded i k b v f next)).via (B.mock i t n)) σ = .pure (some (.summed 0, sentOn a i k b v f next), σ) := rights_pure ..
/-- The shares that the steps of a batch read at a seat. -/
abbrev ownShares (i : Party G) (c : Seat G) : Shares G := (keyIn c.proc.t).toList.map (i, ·, c.share)
theorem take_layer (c : Seat G) (b : isBatch c.proc.t) (armed x) : c.take i W armed (.layer x) =
    Option.map (fun y => (y.1, { c with proc := y.2 }, none)) <$> old c.ring (c.proc.take i (formOf W) (ownShares i c) armed x) :=
  if_pos (isBatch_iff.symm.trans b)
theorem pub_shares {a a' : Seat G} (sh : Shadow a a') : (ownShares i a').map (·.2.1) = (ownShares i a).map (·.2.1) := by
  simp only [ownShares, List.map_map]; rw [sh.2.2.1]; rfl
/-- The tests before a four-round phase opens. -/
def Opens' (W : Wire G) (i : Party G) (armed : List (Request (types G Unit))) (k : ℕ) (r : Request (types G Unit)) (a : Seat G) : Prop :=
  isBatch a.proc.t ∧ a.proc.live ∧ i ∈ a.proc.t.signers ∧ r ∈ armed ∧ ∃ ts b pl, r.aux = .attempts ts ∧
    pool a.proc.memory = some (b, pl) ∧ Sessions.Fresh (formOf W).level (ownShares i a) a.proc.memory (k + 1) b.transcript.task pl.key pl r ts
theorem shut_fast {armed r} {c : Seat G} (n : ¬ Opens' W i armed k r c) : c.take i W armed (.layer (.fast k r)) = pure none := by
  by_cases c₀ : isBatch c.proc.t
  swap; · exact if_neg fun u => c₀ (isBatch_iff.trans u)
  rw [take_layer c c₀]
  unfold Proc.take; dsimp only
  split_ifs with c₁ c₂
  · unfold Proc.fast; split
    · rename_i e; rw [if_pos fun u => n ⟨c₀, c₁, c₂.1, c₂.2, _, _, _, (Prod.mk.inj e).1, (Prod.mk.inj e).2, u⟩]; rfl
    · rfl
  all_goals rfl
theorem Shadow.opens {armed r} {a a' : Seat G} (sh : Shadow a a') (h : Opens' W i armed k r a') : Opens' W i armed k r a := by
  obtain ⟨c₀, c₁, c₂, c₃, ts, b', pl, c₄, c₅, c₆⟩ := h
  obtain ⟨u, u'⟩ | ⟨b, b₁, u, u', lk⟩ := sh.2.2.2.1.2 0
  · simp [pool, u'] at c₅
  simp only [pool, u', Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at c₅
  obtain ⟨_, c₅, rfl, rfl⟩ := c₅
  refine ⟨by rw [sh.2.2.1] at c₀; exact c₀, by rw [sh.2.2.1] at c₁; exact c₁, by rw [sh.2.2.1] at c₂; exact c₂, c₃, ts, b, _, c₄,
    by simp only [pool, u, Option.bind_some, ← lk.result, c₅]; rfl, ?_, pub_shares sh ▸ c₆.2.1, lk.transcript ▸ c₆.2.2⟩
  obtain ⟨v, -⟩ | ⟨_, _, -, v, -⟩ := sh.2.2.2.1.2 (k + 1)
  exacts [v, by cases c₆.1.symm.trans v]
/-- A four-round phase opens. -/
theorem step_fast (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k r) : w.Steps' i run (.inr (.give p (.layer (.fast k r)))) m := by
  by_cases go : ∃ a ∈ (w.S.desk i).procs p, Opens' W i (w.S.desk i).armed k r a
  swap
  · refine (Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩).all
    · rw [shut_fast fun u => go ⟨a, hl, u⟩]; rfl
    · intro a''; rw [shut_fast fun u => go ⟨a, hl, (ok.1.mended w.B).opens u⟩]; exact rights_pure ..
  obtain ⟨A, hl, bt, lv, sg, arm, ts, b₁, p₁, aux, hp, fr⟩ := go
  obtain ⟨n, -⟩ | ⟨_, A', n, hr, ok⟩ := h.procs i hi p <;> cases (Option.mem_def.1 hl).symm.trans n
  obtain ⟨o, H, b, spent, po⟩ := ok.poised lv (by
    simp only [pool, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨_, e, _, u, -⟩ := hp; simp [e, u])
  obtain ⟨t, x, κ, sr, su, pt⟩ := o
  obtain ⟨rfl, -, rfl⟩ : A.proc.t = t ∧ _ ∧ A.ring = κ := po.follows
  set o : Origin G := ⟨A.proc.t, x, A.ring, sr, su, pt⟩
  have ld := po.loaded
  obtain ⟨pl, res⟩ := ld.2.2.2.2.2
  have sh := ok.1.mended (i := i) w.B
  have et := po.follows.1
  obtain ⟨b', eb', lk, pc', pc⟩ := OnBytes.Core.Both.pool_shade (pl := { pl with image := fun n => if spent n then none else pl.image n }) sh.2.2.2.1 po.held (by simp [spend, res])
  cases hp.symm.trans pc
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := id fr
  have free (τ) (u : τ ∈ ts) : ¬ Both.Spent A τ := fun n => c₇ τ u (by
    rcases (Both.spent_iff po.held res τ).1 n with n | n <;> simp [n])
  obtain ⟨q, qu⟩ := Option.isSome_iff_exists.1 (quick_first (o := ora w.g) (ts := ts) (msg := r.msg) res)
  have ev := qu
  rw [quickAt, res, Option.join_some, Option.bind_some, ← quick_spend (spent := spent) (fun τ u n => free τ u ((Both.spent_iff po.held res τ).2 (.inl n))) res, ld.1] at ev
  split at ev
  swap; · cases ev
  rename_i f next ev'
  let v := base w.g (.hash (.opening A.proc.th true ts r.msg))
  have take (c : Proc G) (l) (e₁ : c.live = A.proc.live) (e₃ : c.t = A.proc.t) :
      c.take i (formOf W) l (w.S.desk i).armed (.fast k r) = c.fast i (formOf W) l k r := by
    unfold Proc.take; rw [e₁, if_neg (not_not.2 lv)]; dsimp only; rw [e₃, if_pos ⟨sg, arm⟩]
  have less : ({ spend spent b with result := some (some { pl with image := fun τ => if τ ∈ ts then none else if spent τ then none else pl.image τ }) } : Phase G) =
      spend (fun τ => spent τ ∨ τ ∈ ts) b := by
    simp only [spend, res, Option.map_some]; congr; funext τ; by_cases τ ∈ ts <;> by_cases spent τ <;> simp [*]
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  cases ev
  have att : attemptsOf (⟨i, ⟨b.transcript.task, { request := (ts, r.msg), fast := true } :: b.transcript.past⟩, b.own, [], none, none⟩ : Phase G) = ts := B₀.attempts c₄
  let a' := (w.B.mended i A').proc
  refine Both.talks (k := k) (spent' := fun τ => spent τ ∨ τ ∈ ts) (new := [(.inl (.opening A.proc.th true ts r.msg), v)]) (ln := w.s.lanes) (v := v) (v₀ := v) (prev := 0) (Y := [])
    (M := { A.proc.memory with phases := update (update A.proc.memory.phases 0 (some (spend (fun τ => spent τ ∨ τ ∈ ts) b))) (k + 1) (some _) })
    (c' := { w.B.mended i A' with proc := (sentOn { a' with
      memory.phases := update a'.memory.phases 0 (some { b' with result := some (some { pl with image := fun τ => if τ ∈ ts then none else if spent τ then none else pl.image τ }) })
      phase := update a'.phase k (v, v) } i k ⟨i, ⟨b'.transcript.task, { request := (ts, r.msg), fast := true } :: b'.transcript.past⟩, b'.own, [], none, none⟩ v f next) })
    hG sd h hi hl hr ok po ⟨fun _ u => by cases List.mem_singleton.1 u; rfl, nofun⟩ (fun _ _ u => by cases List.mem_singleton.1 u) (et ▸ sg) (fun _ => .inl) rfl ?_
    (fun _ => ?_) ⟨sh.1, sh.2.1, ?_, ?_, fun n => ?_⟩ (fun _ => rfl) rfl (by simp) (update_self ..)
    (fun n d => by simp [d]) (fun _ => .inl) (fun τ u => (Both.spent_iff (spent := fun τ => spent τ ∨ τ ∈ ts) (b := b) (by simp) res τ).2 (.inl (.inr u))) c₄ (.head _) .first qu nofun
    (fun _ => ⟨c₁, free, c₅, c₆, fun S key n e => ?_⟩) fun u => (u rfl).elim
  · rw [take_layer A bt, take A.proc _ rfl rfl]
    simp only [Proc.fast, aux, hp, if_neg (not_not.2 fr), lefts, runs_map, old_bind, runs_bind, old_want, runs_wish, does_hash, lefts_asked (Sessions.still_asked _)]
    erw [ev']
    dsimp only
    rw [lefts_padded, less]
    simp only [sentOn, update_idem, update_self]
    erw [att]
    rfl
  · have fr' : Sessions.Fresh (formOf W).level (ownShares i (w.B.mended i A')) a'.memory (k + 1) b'.transcript.task pl.key
        { pl with image := fun n => if spent n then none else pl.image n } r ts := by
      refine ⟨?_, pub_shares sh ▸ c₂, lk.transcript ▸ fr.2.2⟩
      obtain ⟨-, u⟩ | ⟨_, _, u, -⟩ := sh.2.2.2.1.2 (k + 1)
      exacts [u, by cases c₁.symm.trans u]
    rw [take_layer _ (by rw [sh.2.2.1]; exact bt), take _ _ (by rw [sh.2.2.1]) (by rw [sh.2.2.1]), Hop.via_map]
    refine rights_map (a := some (_, _)) _ ?_
    simp only [Proc.fast, aux, pc', if_neg (not_not.2 fr'), old_bind, Common.via_bind, a']
    rw [show (w.B.mended i A').proc.th = A.proc.th by rw [sh.2.2.1]]
    refine (rights_then _ (rights_then (f := pure) (rights_cell ..) |>.trans (rights_pure ..))).trans ((rights_then _ (rights_asked (Sessions.still_asked _) ..)).trans ?_)
    rw [lk.transcript]
    erw [ev']
    exact rights_padded ..
  · simp only [sentOn, update_idem, update_self, a']; rw [sh.2.2.1]
  · exact (sh.2.2.2.1.late (k := 0) (less ▸ ⟨lk.1, lk.2, lk.3, rfl, lk.5, lk.6⟩)).late ⟨rfl, by rw [lk.transcript]; rfl, rfl, rfl, rfl, rfl⟩
  · by_cases d : n = k
    · simp [sentOn, d]
    · simp only [sentOn, update_of_ne d]; exact sh.2.2.2.2 n
  · obtain ⟨b₀, l₀, rfl⟩ := Option.map_eq_some_iff.1 po.load
    rw [Both.A, run_batch po.bt] at l₀
    have ky : pl.key = key := (named_at (po.at'.admits po.bt) e _ b₀ l₀).2 pl (by rw [show b₀.result = _ from res]; rfl)
    have pub : (ownShares i A).map (·.2.1) = [key] := by
      obtain ⟨S₀, key₀, K₀, q⟩ := Both.batch_iff.1 po.bt
      obtain ⟨K', q', -⟩ := Task.after_batch q
      cases q'.symm.trans e
      simp only [ownShares, et, q, keyIn]; rfl
    have : r = Both.asks (W := W) key o.t.signers r.msg ts := by
      obtain ⟨sh, S, ms, ax⟩ := r
      cases aux
      have e₁ : sh = _ := c₂
      have e₂ : S = o.t.signers := c₃.trans ((congrArg Task.signers ld.2.1).trans after_signers)
      rw [e₁, e₂, pub, ← ky]
    exact this ▸ (h.static.armed i).2 r arm
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
