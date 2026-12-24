import MoulinCores.Proof.Engine.KeyedFirst.KeysSwap

/-! # First kind on keys: steps after the message, and the whole run -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With Desk look cover testing)
open SeedEngine.Keyed.Proof
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move isAfter Keeps dress unname releases_sender anyDraws)
open Run.Swap (lift serve_quiet aside_serve)
open Run.Stack (Firm Step keysOf derive_eq known_step map_congr_leaves serve_stacked blend)
open Client (Owned)
attribute [local instance] anyDraws
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  {L : Later K} {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} {w : K.Lots Z}
  (ν : Vec 5 Short → PMF Pair) (N : Counts) {o : p.Party → L.Key} (key : Key)
  {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) {pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)}
  {ans : (z : L.Key × Pad p F.Dg) → Prog Q A (z.2.Val F.rings)}
variable {u : Full Z} (sure : Sure Z u) (nm : ℕ → Option (ℕ → Named F.rings)) (fits : Answers L Z w o pad ans)
theorem sent_keyed (t : Notes F C C') (j) (l : Label F.rings) (y) : (t.sent j l y).keyed = t.keyed := by cases l <;> rfl
include fits in
theorem late_seen (x reply) : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (turn (RB := RB) panel L ν N key (.inl (.late x reply)) (home L Z w o nm u)).serve
    (deeper X L opens Z w emb ans) u.1.2.1 = (fun r => (r.1, seen L Z w o r.2)) <$> lateBy panel L Z w N key (wayOn panel L Z w emb pad) x reply u := by
  simp only [turn, lateBy]
  rw [serve_ite, apply_ite (Functor.map _), apply_ite (Functor.map _)]
  refine ite_congr (propext (and_congr_right fun _ => and_congr (admits_named ..) (forall₂_congr fun j _ => home_none ..))) (fun h => ?_) fun _ => rfl
  rw [serve_seq, serve_quiet (g' := fun | .inl z => outer (.inr z) | .inr z => pure z.refuse) (by rintro (z | z) s; exacts [First.Swap.serve_hashed .., rfl]),
    bind_map_left, map_bind, map_bind]
  refine congrArg _ (funext fun r => ?_)
  have e := @booked_some p F C C' x u.1.1 r
  have n := note_named u.1.1.base.toFront u.1.1.more nm (fun _ => {}) 0 r.2 x r.1
  revert e
  simp only [booked]
  erw [n.1, n.2]
  generalize (Option.bind _ _ : Option ((p.Party × Label F.rings) × MoulinCores.Request p)) = b
  intro e
  obtain _ | ⟨⟨j, l⟩, req⟩ := b
  · rcases ht : testing r.2 x r.1 with _ | ⟨a, j, v⟩
    · rfl
    · dsimp only
      rw [serve_seq, map_bind, map_bind]
      erw [serve_seen, bind_map_left]
      refine congrArg _ (funext fun T => ?_)
      rw [shift_eq _ ht, add_assoc reply (u.1.2.2.kept a j), add_comm (u.1.2.2.kept a j)]
      rfl
  · dsimp only
    rw [serve_seq]
    erw [send_seen panel X opens key emb nm fits (u := (((booked x u.1.1 r).1, u.1.2), u.2)) req j l (h.2.2 j (e rfl).1) fun ⟨a, v, y, z⟩ => absurd z ((e rfl).2 a v y)]
    simp only [bind_map_left, map_bind, serve_pure, map_pure, shown_add]
    refine congrArg _ (funext fun m => congrArg Prog.ret (Prod.ext rfl (Prod.ext ?_ rfl)))
    cases l
    case stage a s v =>
      simp only [wipe, seen, home, keep, Notes.sent, unname, First.Stack.dress]
      congr 2; funext b i
      simp only [Pi.add_apply]
      by_cases y : b = a <;> by_cases z : i = j <;> simp [y, z, update_apply, booked]
    all_goals rfl
include sure fits in
theorem ahead_seen (c) : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (ahead panel L ν N o key c (home L Z w o nm u)).serve (deeper X L opens Z w emb ans) u.1.2.1 =
    (fun r => (r.1, seen L Z w o r.2)) <$> hostBy panel X L opens Z w ν N key (wayOn panel L Z w emb pad) c u := by
  have plain {x : Turn F (K.Post B)} (hx : isAfter (.inr x) = false) := plain_seen panel X L opens Z w ν N o key emb ans sure nm hx
  rcases c with z | (z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, reply⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) | j
  · rfl
  rotate_left 4
  · exact collect_seen panel X opens ν N key emb sure nm j n m
  rotate_left
  · exact late_seen panel X opens ν N key emb nm fits x reply
  · exact deposit_seen panel X opens ν N key emb nm fits j y m
  · exact answer_seen panel X opens ν N key emb sure nm fits a j e
  rotate_left
  · simp only [hostBy, Functor.map_map]; exact derive_seen panel X opens ν N key emb sure nm j
  all_goals simp only [ahead, turn, hostBy, Functor.map_map]; exact plain rfl
include sure in
theorem sure_common {x : Turn F (K.Post B)} (hx : isAfter (.inr x) = false) (b) :
    Leaves (fun r => Sure Z (r.2, b)) (lifted emb (common panel X L opens Z w ν N key (.inr (.inl x)) u.1)) :=
  Ends.via (Ends.mono (common_leaves panel X L opens Z w ν N key hx sure.firm) fun r y => ⟨y.1.1.1,
    fun j hj => let z := sure.keyed j (y.1.2.1 ▸ hj); ⟨z.1, y.1.1.2.1 j z.2⟩, y.2.1.1 sure.owned, fun a j e => y.1.2.1 ▸ sure.released a j (y.2.1.2 ▸ e)⟩) _
include sure in
theorem sure_hash (W : Way Z Q A) (z) : Leaves (fun r => Sure Z r.2) (hostBy (RB := RB) panel X L opens Z w ν N key W (.inl z) u) := fun _ => sure
attribute [local irreducible] common lifted in
include sure in
theorem sure_host (W : Way Z Q A) (c) : Leaves (fun r => Sure Z r.2) (hostBy (RB := RB) panel X L opens Z w ν N key W c u) := by
  have plain {x : Turn F (K.Post B)} (hx : isAfter (.inr x) = false) (b) := sure_common panel X opens ν N key W.emb (L := L) (w := w) sure hx b
  rcases c with z | (z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, reply⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) | j
  · exact sure_hash panel X opens ν N key sure W z
  rotate_left 4
  · simp only [hostBy, collectBy]
    refine Ends.bind (plain (x := .collect j n fun _ => {}) rfl u.2) fun r y => ?_
    split
    exacts [Ends.seq _ fun _ => ⟨y.1, y.2, y.3, y.4⟩, y]
  rotate_left
  · simp only [hostBy, lateBy]
    split
    swap
    · exact sure
    rename_i h
    rw [AfterMessage.via_step C N (fun z => outer (.inr z)) _ (fun _ => rfl) (fun _ => rfl) h.1, bind_map_left]
    refine Ends.seq _ fun c => ?_
    have own : Owned C (booked x u.1.1 (AfterMessage.effect C u.1.1.base.desk.book c x)).1.base.toFront := sure.owned.effect c x rfl rfl
    have rel (a j) (e : (AfterMessage.effect C u.1.1.base.desk.book c x).2.releases a j ≠ none) : j ∈ u.1.2.2.keyed :=
      (releases_sender _ c x e).elim (sure.released a j) fun y => h.2.2 j (by rw [y]; rfl)
    split
    · next j l req _ =>
      refine Ends.seq _ fun m => ⟨sure.firm, fun i hi => sure.keyed i (sent_keyed u.1.2.2 j l _ ▸ hi), ?_, fun a i e => (sent_keyed u.1.2.2 j l _).symm ▸ rel a i ?_⟩
      · cases l <;> exact own
      · cases l <;> exact e
    · exact Ends.seq _ fun _ => ⟨sure.firm, sure.keyed, own, rel⟩
    · exact ⟨sure.firm, sure.keyed, own, rel⟩
  · simp only [hostBy, depositBy]
    split
    exacts [Ends.map _ fun _ => ⟨sure.1, sure.2, sure.3, sure.4⟩, sure]
  · simp only [hostBy, answerBy]
    split
    · split
      exacts [sure, Ends.map _ fun _ => ⟨sure.1, sure.2, sure.3, sure.4⟩]
    · exact sure
  rotate_left
  · simp only [hostBy, common, relay, down, derive_eq, serve_pure, map_pure, lifted, via_pure]
    by_cases d : 1 < p.N ∧ Run.Stack.Admitted u.1.2.1 j
    · rw [if_pos d]
      refine ⟨sure.1, fun i hi => ?_, sure.3, fun a i e => .inr (sure.4 a i e)⟩
      rcases hi with rfl | hi
      exacts [d, sure.2 i hi]
    · rw [if_neg d]; exact ⟨sure.1, sure.2, sure.3, sure.4⟩
  all_goals simp only [hostBy]; exact Ends.map' (plain rfl u.2) fun _ y => y

variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
variable (L) in
/-- The run inside its tables, for a host `h`. -/
def within (h : Key → (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Home L → Code B RB L (Reply K RB c × Home L)) :
    Code B RB L (Prop × List (Title F.rings F.Dg)) := do
  let key ← sample (ideal Stock.key); let y ← sample (show' key.2.1)
  let r ← (P y).serve (h key) {}
  pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.base.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.base.desk.book.signed, r.2.log)
include fits in
/-- **The run above the stack is the run with `relay`.** -/
theorem run_seen : Prod.fst <$> (aside (fun _ => unif Out) (aside Table.law (within L show' P (ahead panel L ν N o)))).serve (below X L opens Z w emb ans) (K.first Z w) =
    playBy panel X L opens Z w ν N (wayOn panel L Z w emb pad) show' P := by
  have out {U : Type} {V : U → Type} (ν : (y : U) → PMF (V y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ U) (Two A V) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [aside_serve, aside_serve, out, out, playBy]
  congr 2
  simp only [within, inner, serve_seq, serve_sample, bind_map_left, map_bind, serve_stacked]
  refine congrArg _ (funext fun key => congrArg _ (funext fun y => ?_))
  have := serve_both (h := Frame.Supply.stacked (ahead panel L ν N o key) (deeper X L opens Z w emb ans))
    (h' := hostBy panel X L opens Z w ν N key (wayOn panel L Z w emb pad)) (wipe L Z) (seen L Z w o) (seen L Z w o) (fun _ => rfl)
    (I := Sure Z) (fun c s t i e => ?_) (fun c t i => sure_host panel X opens ν N key i (wayOn panel L Z w emb pad) c) (P y)
    (s := ({}, K.first Z w)) (t := (({}, K.first Z w, {}), fun _ _ _ => none, [])) ⟨Run.Stack.firm_first w, nofun, Client.owned_start, nofun⟩ ?_
  · let k (r : (Bytes × Sig) × Home L × K.Memory Z) : First.Code F Q A (Prop × List (Title F.rings F.Dg)) := do
      pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.base.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.base.desk.book.signed, r.2.1.log)
    refine Eq.trans ?_ ((congrArg (· >>= k) this).trans (bind_map_left ..))
    rw [bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    have e {Q' : Type} {R' : Q' → Type} (h : Bytes → Prog Q' R' Out) : accepts h 55 key.pub.pk r.1.1 r.1.2 = (accepts (call : Bytes → Common.P Out) 55 key.pub.pk r.1.1 r.1.2).via h := by
      rw [via_accepts']; simp only [via_call]
    simp only [k]
    rw [e, e (Q' := (Q ⊕ Bytes) ⊕ _)]
    erw [serve_quiet (g' := fun z => outer (.inr z)) (L := deeper X L opens Z w emb ans) (fun z s => First.Swap.serve_hashed ..), bind_map_left]
  · obtain ⟨s, m⟩ := s
    obtain ⟨a, rfl⟩ := Prod.mk.inj e
    have : s = home L Z w o s.more.named t := congrArg (fun h : Home L => ({ h with toHome := dress s.more.named h.kept h.toHome } : Home L)) a
    rw [this, ← ahead_seen panel X opens ν N key emb i s.more.named fits c, Frame.Supply.stacked, Functor.map_map]
  · simp only [wipe, seen, home, unname, First.Stack.dress]
    congr 2
    · congr 1; exact (add_zero _).symm

end MoulinCores.Run.First.Keyed
