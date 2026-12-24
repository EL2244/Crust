import Ml87.Glaze.Groups.Proof.Early.Join
import Ml87.Glaze.Groups.Proof.Early.Product
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Pool` for keys on small groups.
/-! # Toss, Link, Check and the pass, with shares and with shares kept back -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Common.Channels (Twin)
variable {Γ : Setting} {τ : Testing} {S : Session Γ} {C : Finset (Party Γ.ρ)} {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ))
variable {i : Party Γ.ρ} {mem : Memos Γ} {co : Shares Γ} {has : Sid × Party Γ.ρ → Prop} {x : Ideal S × σ} {x' : Ideal (deferred S) × σ}

/-- The reply with the shares of the links added. -/
def mend (y : Said₂ Γ) (u : Option (List Four)) : Said₂ Γ := match y with | .links l t => .links (List.zipWith (· + ·) l (u.getD [])) t | y => y
/-- The call that lets the waiting calls through. -/
def flushing (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (id : Sid) {α : Type} (b : α × Ideal (deferred S) × σ) : PMF ((α × Option (List Four)) × Ideal (deferred S) × σ) :=
  ((deferred S).net (· ∈ C) (.inr (id, i)) b.2.1.1).map fun r => ((b.1, r.1), (r.2, b.2.1.2), b.2.2)
def Synced (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (mem : Memos Γ) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop)
    (a : (Said₂ Γ × State₂ Γ) × Ideal S × σ) (b : ((Said₂ Γ × State₂ Γ) × Option (List Four)) × Ideal (deferred S) × σ) : Prop :=
  a.1.1 = mend b.1.1.1 b.1.2 ∧ Again C i mem co has a.1.2 b.1.1.2 a.2 b.2
theorem flush_idle (idle : Idle mem) (y) (z : S.State) : (deferred S).net (· ∈ C) (.inr y) (z, mem) = .pure ((mem y).links, z, mem) := by
  have : ({ mem y with waiting := [] } : Memo Γ) = mem y := by rw [← idle y]
  simp only [idle y, List.foldlM_nil, pure, PMF.pure_map, this, update_eq_self]
variable {s : State₂ Γ} {id : Sid}
theorem synced_refused (idle : Idle mem) (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x') :
    Twin (Synced C i mem co has) (.pure ((.inner .refused, s), x)) (flushing C i id ((.inner .refused, s.1, lowered s.2), x')) := by
  rw [flushing, low.1, flush_idle idle, PMF.pure_map]
  exact .pure ⟨rfl, mem, co, has, fun _ _ => ⟨rfl, rfl, .rfl⟩, idle, rfl, h, rfl, low.2⟩
/-- A call of the party waits, and then goes through. -/
theorem synced_call (hi : i ∉ C) (idle : Idle mem) (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x') {p q : Round Γ} (e : s.2 id = some p) {y : Run Γ} {m : Memo Γ} {a : y.Ans}
    (wait : (deferred S).own (· ∈ C) i y (x.1.1, mem) = .pure (a, x.1.1, update mem (id, i) { m with waiting := [y] })) (seat : Seated { m with waiting := [] } q)
    (coins : q.coins = p.coins) (five : p.step ≠ 5) {said said' : Said₂ Γ} (alike : said = mend said' m.links) :
    Twin (Synced C i mem co has) (lawWith (below (C := C) E τ S i) (run₂ y >>= fun _ => pure (said, s.1, update s.2 id (some q))) x)
      ((lawWith (below (C := C) E τ (deferred S) i) (run₂ y >>= fun _ => pure (said', s.1, update (lowered s.2) id (some (lower q)))) x').bind (flushing C i id)) := by
  rw [lawWith_seq, lawWith_seq, run₂, lawWith_call, lawWith_call, below, below, low.1, wait]
  simp only [PMF.pure_map, PMF.pure_bind, lawWith_pure, flushing, update_self, update_idem, List.foldlM_cons, List.foldlM_nil, bind_pure, PMF.map_comp, PMF.bind_map, comp_def]
  refine .maps _ fun r _ => ⟨alike, update mem (id, i) { m with waiting := [] }, co, has, fun y ne => ⟨update_of_ne (fun z : y = (id, i) => ne (congrArg Prod.snd z)) .., rfl, .rfl⟩, fun y => ?_,
    by rw [lowered_update], h.put e (fun j c => update_of_ne (fun z => c (Prod.ext_iff.1 z).1) ..) (by rwa [update_self]) coins (absurd · five), rfl, low.2⟩
  by_cases c : y = (id, i)
  · rw [c, update_self]
  · rw [update_of_ne c]; exact idle y
theorem easy_bind' {α β β' γ : Type} {p : Calls₂ Γ α} (hp : Only Easy p) (h : Low C mem co has x x') {f : α → Calls₂ Γ β} {g : α → Calls₂ Γ β'} {t : β' × Ideal (deferred S) × σ → PMF γ}
    {Rel : β × Ideal S × σ → γ → Prop}
    (k : ∀ a z z', Low C mem co has z z' → Twin Rel (lawWith (below (C := C) E τ S i) (f a) z) ((lawWith (below (C := C) E τ (deferred S) i) (g a) z').bind t)) :
    Twin Rel (lawWith (below (C := C) E τ S i) (p >>= f) x) ((lawWith (below (C := C) E τ (deferred S) i) (p >>= g) x').bind t) := by
  rw [lawWith_seq, lawWith_seq, PMF.bind_bind]
  exact (twin_run (T := fun _ => True) (twin_easy E) hp (Witness.leaves_all _ fun _ => trivial) h).bind fun a b r => by rw [← r.1]; exact k _ _ _ r.2.2
theorem twin_pool (hi : i ∉ C) (idle : Idle mem) (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x') {y : In₂ Γ} (w : y.waits = some id) :
    Twin (Synced C i mem co has) (lawWith (below (C := C) E τ S i) (Trials.poolStep i s id y) x)
      ((lawWith (below (C := C) E τ (deferred S) i) (Trials.poolStep i (s.1, lowered s.2) id y) x').bind (flushing C i id)) := by
  have no {z : Ideal S × σ} {z'} (low : Low C mem co has z z') : Twin (Synced C i mem co has) (lawWith (below (C := C) E τ S i) (pure (.inner .refused, s)) z)
      ((lawWith (below (C := C) E τ (deferred S) i) (pure (.inner .refused, s.1, lowered s.2)) z').bind (flushing C i id)) := by
    rw [lawWith_pure, lawWith_pure, PMF.pure_bind]; exact synced_refused idle h low
  rw [Trials.poolStep, Trials.poolStep]
  dsimp only
  cases e : s.2 id with
  | none => rw [show lowered s.2 id = none by rw [lowered, e]; rfl]; exact no low
  | some p =>
  rw [show lowered s.2 id = some (lower p) by rw [lowered, e]; rfl]
  obtain ⟨seat, -⟩ := h.seat id p e
  obtain ⟨u, took, coins⟩ := seat.took
  refine easy_bind' E (only_map _ (easy_hash _)) low fun tr z z' low => ?_
  cases y with
  | toss _ lines =>
    cases w
    simp only [Round.next, apply_ite (Functor.map _), _root_.map_bind, map_pure, Option.elim_some, Option.elim_none]
    by_cases c : p.step = 1 ∧ lines i = p.own ∧ ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks
    swap; · rw [if_neg c, if_neg (by exact c)]; exact no low
    rw [if_pos c, if_pos (by exact c)]
    refine easy_bind' E (only_members fun l => by exact easy_post (z := .accept id l (lines l)) trivial) low fun _ z z' low => ?_
    refine .congr rfl ?_ (synced_call E hi idle h low e (q := { p with step := 2, lines }) (m := { mem (id, i) with sealed := True }) (a := ()) ?_
      ⟨seat.flag, seat.took, by simp, by simpa [c.1] using seat.lam, by simpa [c.1] using seat.vouched⟩ rfl (by omega) (said' := .secret p.secret) rfl)
    · simp only [lower, c.1]; rfl
    · refine (if_neg hi).trans ?_
      simp only [idle (id, i), List.nil_append]
      rw [if_pos ⟨by rw [took]; nofun, by rw [seat.sealed]; omega⟩]; rfl
  | link _ secrets =>
    cases w
    simp only [Round.next, _root_.map_bind]
    refine easy_bind' E (only_members fun l => by exact easy_ora _) low fun cms z z' low => ?_
    by_cases c : p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).commit
    swap; · rw [if_neg c, if_neg (by exact c)]; exact no low
    rw [if_pos c, if_pos (by exact c)]
    simp only [_root_.map_bind]
    refine easy_bind' E (easy_ora _) low fun seed _ _ low => easy_bind' E (easy_ora _) low fun lam _ _ low => easy_bind' E (easy_ora _) low fun Υ _ _ low =>
      easy_bind' E (easy_post (by trivial)) low fun ok z z' low => ?_
    cases ok
    · exact no low
    simp only [if_true, _root_.map_bind, map_pure, Option.elim_some]
    refine .congr rfl ?_ (synced_call E hi idle h low e (q := { p with step := 3, secrets, seed, lam, tie := p.ν + Matrix.mulVec Υ (hat p.κ) }) (m := { mem (id, i) with lam := some lam }) (a := ()) ?_
      ⟨seat.flag, seat.took, by simpa [c.1] using seat.sealed, rfl, by simpa [c.1] using seat.vouched⟩ rfl (by omega)
      (said' := .links ((List.range p.order.quartets).map fun g => linkOf lam ((0 + p.pads) g).1 ((0 + p.pads) g).2) (p.ν + Matrix.mulVec Υ (hat p.κ))) ?_)
    · simp only [lower, c.1]; rfl
    · refine (if_neg hi).trans ?_
      simp only [idle (id, i), List.nil_append]
      rw [if_pos ⟨by rw [seat.sealed]; omega, by rw [seat.lam, if_neg (by omega)]⟩]; rfl
    · simp only [mend, Memo.links, took, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, List.zipWith_map, List.zipWith_self]
      refine congrArg (Said₂.links · _) (List.map_congr_left fun g _ => ?_)
      simp only [Round.link, coins, ← linking_apply, ← map_add, Pi.add_apply, Pi.zero_apply, zero_add, add_zero, add_comm, Prod.mk.eta]
  | check _ links ties marked =>
    cases w
    simp only [Round.next, apply_ite (Functor.map _), _root_.map_bind, map_pure, Option.elim_some, Option.elim_none]
    by_cases c : p.step = 3 ∧ ties i = p.tie ∧ links.length = p.order.quartets
    swap; · rw [if_neg c, if_neg (by exact c)]; exact no low
    rw [if_pos c, if_pos (by exact c)]
    refine easy_bind' E (only_members fun l => ?_) low fun ok z z' low => ?_
    · split
      · trivial
      · exact only_bind (easy_ora _) fun _ => easy_post (by trivial)
    split
    swap; · exact no low
    refine .congr rfl ?_ (synced_call E hi idle h low e (q := { p with step := 4, links, ties }) (m := { mem (id, i) with vouched := True }) (a := ()) ?_
      ⟨seat.flag, seat.took, by simpa [c.1] using seat.sealed, by simpa [c.1] using seat.lam, by simp⟩ rfl (by omega) (said' := .inner .done) rfl)
    · simp only [lower, c.1]; rfl
    · refine (if_neg hi).trans ?_
      simp only [idle (id, i), List.nil_append]
      rw [if_pos ⟨by rw [seat.lam, if_pos (by omega)], by rw [took, c.2.2]; rfl, by rw [seat.vouched]; omega⟩]; rfl
  | _ => cases w
theorem twin_pass (hi : i ∉ C) (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x') :
    Twin (fun a b => b.1.2 = (a.1.2.1, lowered a.1.2.2) ∧ Holds i mem co has a.1.2.1.2.1 a.1.2.2 ∧ Low C mem co has a.2 b.2)
      (lawWith (below (C := C) E τ S i) (Trials.poolStep i s id (.ready id)) x) (lawWith (below (C := C) E τ (deferred S) i) (Trials.poolStep i (s.1, lowered s.2) id (.ready id)) x') := by
  rw [Trials.poolStep, Trials.poolStep]
  dsimp only
  cases e : s.2 id with
  | none => rw [show lowered s.2 id = none by rw [lowered, e]; rfl]; exact .pure ⟨rfl, h, low⟩
  | some p =>
  rw [show lowered s.2 id = some (lower p) by rw [lowered, e]; rfl]
  obtain ⟨seat, -⟩ := h.seat id p e
  obtain ⟨u, took, coins⟩ := seat.took
  refine easy_bind E (only_map _ (easy_hash _)) low fun tr z z' low => ?_
  simp only [Round.next]
  by_cases c : p.step = 4
  swap; · rw [if_neg c, if_neg (by exact c)]; exact .pure ⟨rfl, h, low⟩
  rw [if_pos c, if_pos (by exact c), lawWith_map, lawWith_map, lawWith_map, lawWith_map, run₂, lawWith_call, lawWith_call, below, below, low.1,
    show (deferred S).own (· ∈ C) i (.passed id) (z.1.1, mem) = _ from if_neg hi]
  simp only [PMF.map_comp]
  refine .maps _ fun ⟨r, _⟩ _ => ?_
  cases r with
  | none => exact ⟨rfl, h, rfl, low.2⟩
  | some v =>
    refine ⟨?_, h.put (q := { p with step := 5, coins := if p.late then v + p.pads else p.coins }) e (fun _ _ => rfl)
      ⟨seat.flag, ⟨u, took, by simp only [seat.flag]; exact coins⟩, by simpa [c] using seat.sealed, by simpa [c] using seat.lam, by simpa [c] using seat.vouched⟩
      (by simp only [seat.flag]; rfl) (fun _ => rfl), rfl, low.2⟩
    simp only [comp_apply, took, Option.bind_some, Option.map_some, Option.elim_some, lowered_update, lower, seat.flag, coins]
    rfl

end Glaze.Game.Joined.Delay
