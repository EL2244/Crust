import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFirstF
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreJoinStart
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open Both First
open MoulinHelped.Sealed.OnBytes.Core (lookup_at lookup_ne)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
namespace First

/-- A live process that has taken no reply is as its start left it, and so is its shadow. -/
theorem fresh_seat {a a'} (ok : w.ProcOk i a a') (lv : a.proc.live) (d0 : a.proc.depth = 0) : ∃ t s n pt κ x x' sent ab,
    a = ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ ∧ w.B.mended i a' = ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x', sent, ab⟩ ∧
    heldIn W (w.S.desk i).named i t pt = some (x, κ) ∧ w.Mailed i a := by
  obtain ⟨e, hd⟩ : a.proc = { t := a.proc.t, source := a.proc.source, nonce := a.proc.nonce, parts := a.proc.parts } ∧ heldIn W (w.S.desk i).named i a.proc.t a.proc.parts = some (a.share, a.ring) ∧ w.Mailed i a := by
    refine (ok.2.2.2.2.2 lv).resolve_right fun ⟨o, H, _, _, _, a₁, _, _, _, _, k⟩ => ?_
    have : a.proc.memory.batch.isSome := k.elim (fun k => k.1 ▸ (k.2.1.stage a₁.2.2.1 a₁.mem).2.2.2.2.1) fun ⟨_, _, _, _, e, b, _, e', _⟩ => by
      rw [e]; exact (owned_at a₁.2.2.1 a₁.mem).batched (k := 0) (by have := congrArg Option.isSome e'; rwa [Option.isSome_map] at this)
    simp [Proc.depth, this] at d0
  obtain ⟨e₁, e₂, e₃, ⟨sb, sp⟩, qk⟩ := ok.1.mended (i := i) w.B
  have qn : (w.B.mended i a').proc.quick = fun _ => none := funext fun k => Option.not_isSome_iff_eq_none.1 (by rw [qk k, e]; simp)
  refine ⟨_, _, _, _, a.ring, a.share, (w.B.mended i a').share, a.sent, a.about, by rw [← e], ?_, hd⟩
  have : (w.B.mended i a').proc.memory = {} := by
    generalize (w.B.mended i a').proc.memory = μ at sb sp
    rw [e] at sb sp
    obtain ⟨b, ph⟩ := μ
    obtain ⟨-, rfl⟩ | ⟨_, _, u, -⟩ := sb
    · exact congrArg _ (funext fun k => ((sp k).resolve_right fun ⟨_, _, u, _⟩ => nomatch u).2)
    · cases u
  generalize w.B.mended i a' = c at e₁ e₂ e₃ this qn
  obtain ⟨q, κ, x, st, ab⟩ := c
  dsimp only at e₁ e₂ e₃ this qn
  rw [e₁, (Prod.mk.inj e₂).1, (Prod.mk.inj e₂).2, e₃, this, qn, e]
/-- The reply fails a test, and the process drops. -/
theorem dropped (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) {t s n pt κ x x' sent ab a' new y} {tk : List Ct} (ok : w.ProcOk i ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ a')
    (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (took : ∀ (c : Handed G) v, (.inr (.inr (.inl c)), v) ∈ new → ∀ j, c j ∈ tk) :
    let b : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x, sent, ab⟩; let b' : Seat G := { b with share := x' }
    let e : Event (layered W) := .step i run y {} []
    Both.Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (Both.placed (w.S.desk i) p (some b))⟩, { w.s with seen := new ++ w.s.seen, took := tk ++ w.s.took },
      shell w.B (w.booked i p b').desk (w.B.log.add e), w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  intro b b' e
  let N : Notes G := { hashed w.s new with took := tk ++ w.s.took }
  have V₀ := h.wider (dS := update w.S.desk i (Both.placed (w.S.desk i) p none)) A tr (later_step (i := i) (run := run) w.S.log y {} []) (recs_placed _ _ _)
  have V : w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) := { V₀ with }
  have g := (h.mono (Nat.le_succ m)).grow (y' := none) V (h.names_ext V rfl rfl
    (fun c v u => (List.mem_append.1 u).elim (fun u => .inr fun j => List.mem_append_left _ (took c v u j)) .inl) (List.subset_append_right ..)
    (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) fun _ => .inl) (h.stores_grown V rfl)
  have := g.seat (p := p) (a := b) (a' := b') A hi ⟨⟨rfl, rfl, rfl, ⟨.inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, ok.2.1, ok.2.2.1, V.seen ok.2.2.2.1, ok.2.2.2.2.1, nofun⟩
    (.dead fun u => nomatch u.1)
  rw [seated_grown h.static.log] at this; exact this
/-- The process has sent its message of round 2. -/
theorem settled (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) {o : Origin G} {N x y sent ab a' κ₀ x' σ roots dealt bs d z sown used}
    (ok : w.ProcOk i ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts }, κ₀, o.share, sent, ab⟩ a') (mk : y.mark = some (o.t, o.x.rid, 0)) :
    let e : Event (layered W) := .step i run x y []; let w₀ := w.grown i p N e
    let w' := w₀.richer roots dealt bs (((o.x.th, i), w.msg o []) :: w.B.said) d z sown used
    let b : Seat G := ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts, rid := o.x.rid, first := o.x.th, th := o.x.th, memory := (w.A o []).2, age := 1 }, o.ring, o.share, sent, ab⟩
    let b' : Seat G := { b with proc.memory := (opened σ o.t i).2, share := x' }
    w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) → w₀.Inv (m + 1) → w₀.At i o o.x.th [] → w'.Inv m → w'.Known o →
    (¬ isBatch o.t → σ = shift w.g w.K o) →
    Both.Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (Both.placed (w.S.desk i) p (some b))⟩, noted w.s N,
      shell w'.B (w.booked i p b').desk (w.B.log.add e), d, z, w'.u, used, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  intro e w₀ w' b b' V g a I kn sg
  obtain rfl := a.1
  have A := V.apart
  have rn : w.A o [] = opened (streams w.g w.K o) o.t o.x.i := First.run_nil a.2.2.1 a.mem
  have fc := opened_facts (t := o.t) (i := o.x.i) (streams w.g w.K o)
  have mark : ages (w.S.log.add e) o.x.i o.x.rid = 0 :: ages w.S.log o.x.i o.x.rid := by
    obtain ⟨wd, c, mk', st, nm, tu, ch⟩ := y; cases mk; exact ages_step ..
  have := I.seat (p := p) (a := b) (a' := b') A hi ⟨⟨rfl, rfl, rfl, by show Shade (w.A o []).2 _; rw [rn]; exact opened_shade .., fun _ => rfl⟩, ok.2.1, ok.2.2.1, V.seen ok.2.2.2.1,
      trivial, fun _ => .inr ⟨o, [], ⟨rfl, rfl, rfl⟩, rfl, fun k c u => ((opened_facts σ).2.2.2 c u).trans (sg k), a, nofun, kn, rfl,
      fun k u => by cases Nat.lt_one_iff.1 u; exact mark ▸ .head _, .inl ⟨rfl, sent_nil a.2.2.1 a.mem, rfl, fun _ => lookup_at, nofun, ?_,
        fun _ _ => by show ¬ commits (w.A o []).2; rw [rn]; exact fc.2.1, fun _ _ => Nat.zero_lt_succ 3, fun _ => rfl⟩⟩⟩
    ⟨fun f v₀ o' th' H c ts msg bg sd' ln _ _ er lt => ?_, fun v v₀ o' th' H c ts msg Y sp bg sm ln _ _ er lt => ?_⟩
  · simp only [w', w₀, seated, grown, Both.ext, update_self, update_idem] at this
    rw [← h.static.log]; exact this
  · show o.x.i ∈ tagging o.t 1
    by_cases bt : isBatch o.t
    · rw [Core.tagging_batch bt, taggers, if_neg (by decide)]; exact Core.everyone_batch bt ▸ a.mem
    · rw [tagging_early bt (by decide)]; exact a.mem
  all_goals
    have bg₁ : w₀.Began o.x.i _ v₀ o' th' H c ts msg := ⟨bg.1, bg.2.1, bg.2.2.1, bg.2.2.2.1, g.known A bg.1 bg.2.2.2.2.2.2.2.1, bg.2.2.2.2.2⟩
    have er : o'.x.rid = o.x.rid := er.symm
    have dup (u : 0 ∈ ages w.S.log o.x.i o'.x.rid) : False := by
      rw [er] at u ln; exact (List.nodup_cons.1 (mark ▸ ln : (0 :: ages w.S.log o.x.i o.x.rid).Nodup)).1 u
  · have old : w.Opened f v₀ o.x.i := by
      cases f
      swap; · exact sd'
      have ne : (v₀, o.x.i) ≠ (o.x.th, o.x.i) := fun u => by cases u; exact a.ne_led A bg.seen .first
      show (w.B.said.lookup (v₀, o.x.i)).isSome
      rw [← lookup_ne (c := w.msg o []) ne]; exact sd'
    exact (dup ((h.phases.opened _ _ _ _ _ _ _ _ _ (h.began_old V old bg₁) old).2.2.2.2.2.2.1 0 (Nat.succ_pos _))).elim
  · have A' : w.s.seen.Apart := Seen.Apart.mono A V.seen
    exact (dup ((h.told_line A' sp (h.spoke_old V sp bg₁ sm) (h.summed_old V bg.seen sp sm)).1 0 (Nat.succ_pos _))).elim
theorem true_three {g : Fix G} {a b c} {l : Seen G} {n} (h : True' g l n) (ha : True' g [a] []) (hb : True' g [b] []) (hc : True' g [c] []) : True' g (a :: b :: c :: l) n :=
  ⟨fun y u => by
    simp only [List.mem_cons] at u; rcases u with rfl | rfl | rfl | u
    exacts [ha.1 _ (.head _), hb.1 _ (.head _), hc.1 _ (.head _), h.1 y u], h.2⟩
theorem true_heard {g : Fix G} (x) : True' g [heard g x] [] := ⟨fun y u => by rw [List.mem_singleton.1 u]; rfl, nofun⟩
theorem true_handed {g : Fix G} (x) : True' g [handed g x] [] := ⟨fun y u => by rw [List.mem_singleton.1 u]; rfl, nofun⟩
theorem depth_one {t s n pt rid th} (y : Streams G) : ({ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (opened y t i).2 } : Proc G).depth = 1 :=
  if_pos (opened_facts y).2.2.1
/-- If no hash has collided after the step, none has on the way. -/
theorem apart_before {a x} {s : Mid G} (hl : (w.S.desk i).procs p = some a) (e : ∃ q, lefts w.g i (a.take i W (w.S.desk i).armed x) w.s = lefts w.g i q s)
    (A : (w.left i (.inr (.give p x))).2.Good) : s.Good := by
  obtain ⟨q, e⟩ := e
  refine apart_runs (g := w.g) i q s ?_
  rw [← e]
  rcases v : lefts w.g i (a.take i W (w.S.desk i).armed x) w.s with ⟨_ | ⟨wd, b, y⟩, s'⟩
  · rw [left_none hl v] at A; exact A
  · rw [left_some hl v] at A; exact A
end First

/-- The reply to round 1 of a batch. -/
theorem step_first (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (nonces list) : w.Steps i run (.inr (.give p (.layer (.first nonces list)))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ isBatch a.proc.t ∧ a.proc.live ∧ a.proc.depth = 0
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    · simp only [Seat.take, Proc.take]; split_ifs with b u v
      exacts [(go ⟨a, hl, First.batch_iff.2 b, u, v⟩).elim, rfl, rfl, rfl]
    · have sh := ok.1.mended (i := i) w.B
      simp only [Seat.take, Proc.take]; split_ifs with b u v
      exacts [(go ⟨a, hl, by rw [sh.2.2.1] at b; exact First.batch_iff.2 b, by rw [sh.2.2.1] at u; exact u, sh.public.1 ▸ v⟩).elim, rights_pure .., rights_pure .., rights_pure ..]
  obtain ⟨a, hl, bt, lv, d0⟩ := go
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · rw [hl] at u; cases u
  cases hl.symm.trans u
  obtain ⟨t, s, n, pt, κ, x, x', sent, ab, rfl, e', hd, ml⟩ := fresh_seat ok lv d0
  have take (x) : Seat.take i W ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ (w.S.desk i).armed (.layer (.first nonces list)) =
      Option.map (fun y => (y.1, ⟨y.2, κ, x, sent, ab⟩, none)) <$> old κ (Proc.begin { t := t, source := s, nonce := n, parts := pt } i (formOf W) ((keyIn t).toList.map (i, ·, x)) nonces list) :=
    if_pos (First.batch_iff.1 bt)
  by_cases bad : list i ≠ base w.g (.hash (.part [])) ∨ nonces i ≠ n
  · refine Both.steps_shell (wd := .nothing) (b := ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x, sent, ab⟩) (y := none)
      (s' := { w.s with seen := [First.heard w.g (.part 0 0 ⟨none, none, i, []⟩)] ++ w.s.seen, took := [] ++ w.s.took }) h hl hr ?_ fun A _ _ =>
      ⟨.nothing, ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x', sent, ab⟩, none, w.B, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_, by rw [e']; rfl, ⟨rfl, rfl⟩,
        fun _ _ => acts_pure .., by rw [e']; exact dropped h hi ok A.1 (true_heard _) fun _ _ u => nomatch List.mem_singleton.1 u⟩
    · rw [take, lefts, runs_map]; unfold Proc.begin
      rw [old_bind, show runs w.g true true true true i _ w.s = _ from lefts_then _ (lefts_hash ..), if_pos (by exact bad)]; rfl
    · rw [e', take, Hop.via_map]; unfold Proc.begin
      refine rights_map (a := some (Word.nothing, ({ t := t, source := s, nonce := n, parts := pt, live := false } : Proc G))) _ ?_
      rw [old_bind, Common.via_bind, rights_then _ (mock_hash _), if_pos (by exact bad)]; exact rights_pure ..
  push_neg at bad
  let rid := base w.g (.hash (.rid pt (rowOf t.parties pt nonces).row)); let th := base w.g (.hash (.view rid list.common list.row))
  let o : Origin G := ⟨t, ⟨i, s, th, rid, n⟩, κ, x, fun _ => true, pt⟩
  let l : Seen G := First.heard w.g (.view rid {} (listAmong t.parties list)) :: First.heard w.g (.rid t (rowOf t.parties pt nonces)) :: First.heard w.g (.part 0 0 ⟨none, none, i, []⟩) :: w.s.seen
  have up : w.s.seen ⊆ l := fun _ u => .tail _ (.tail _ (.tail _ u))
  have mp : i ∈ t.parties := Core.everyone_batch bt ▸ ok.2.2.1
  have td : Tied W w.g l w.s.sends κ o o.x.th [] := .batch (rowOf t.parties pt nonces) (listAmong t.parties list) (First.batch_iff.1 bt) rfl ⟨(if_pos mp).trans bad.2, rfl⟩
    (up ok.2.2.2.1) (.tail _ (.head _)) (.head _)
  have rn : w.A o [] = First.opened (OnBytes.Core.streams (narrow w.g) (keysOf w.g w.K i κ) i rid) t i := by rw [Both.A, First.run_nil ok.2.1 ok.2.2.1, streams_batch bt]
  intro A
  have A' : l.Apart := by
    refine (apart_before (s := { w.s with seen := l }) hl ?_ A).1
    rw [take, map_eq_pure_bind]; unfold Proc.begin
    rw [old_bind, LawfulMonad.bind_assoc, lefts_then _ (lefts_hash ..), if_neg (by simp [bad.1, bad.2, Hashed.raw]), old_bind, LawfulMonad.bind_assoc, lefts_then _ (lefts_hash ..),
      old_bind, LawfulMonad.bind_assoc, lefts_then _ (lefts_hash ..)]
    exact ⟨_, rfl⟩
  revert A
  obtain ⟨s', ⟨ks, ns, rfl, hks, hns⟩, L⟩ := left_begin (g := w.g) (K := w.K) (κ := κ) (s := w.s) (u := s) hi ((heldIn_new hd).trans (by obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 bt; rw [show t = _ from e]; rfl)) (admitted (share := x) ok.2.1 ok.2.2.1 bt) bad rfl rfl
    (clear (o := o) (s := { w.s with seen := l }) A' rfl up h ⟨hi, ok.2.2.1, κ, hd, td⟩ bt rfl rfl rfl)
  let b : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 }, κ, x, sent, ab⟩
  have dep : b.proc.depth = 1 := by show Proc.depth { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 } = 1; rw [rn]; exact depth_one _
  let wd : Word G := .deal (w.msg o []) ((places t i).map fun c => base w.g (.bindSeed (seeds w.g o.x c) n (G.point i) c))
    ((partners t i).map fun j => base w.g (.bindKey (rk w.g w.K i κ rid j) rid (nums none ∅ (pairOf i j).1 (pairOf i j).2)))
  let N : Notes G := { notes w.s with seen := l, kinds := ks ++ w.s.kinds, names := w.s.names ++ ns }
  refine Both.steps_shell (wd := wd) (b := b) (y := none) (s' := noted w.s N) h hl hr ?_ fun _ _ cp => ?_
  · rw [take, lefts, runs_map, show runs w.g true true true true i _ w.s = _ from L]
    simp only [wd, b, Both.msg, msgAt, show runAt W w.g w.K o [] = _ from rn]; rfl
  have st : stamp ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ b = some (t, rid, 0) := if_neg (by rw [dep]; simp)
  let e : Event (layered W) := .step i run (.inr (.give p (.layer (.first nonces list)))) (spoke' i wd ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ b none) []
  have V : w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) :=
    ⟨up, fun _ => id, fun _ _ => id, fun _ => id, fun _ _ _ => id, later_step .., recs_placed _ _ _, A', true_three h.static.seen (true_heard _) (true_heard _) (true_heard _)⟩
  have at' : (w.grown i p N e).At i o o.x.th [] := ⟨rfl, hi, ok.2.1, ok.2.2.1, ⟨κ, holds_ext V hd, td⟩, fun j => (if_pos (.inl bt)).mpr rfl⟩
  have kd := td.kind; rw [show isBatch o.t = true from bt] at kd
  have g : (w.grown i p N e).Inv (m + 1) := h.grow V (h.names_ext V rfl rfl (fun c v u => .inl (by simpa [N, l] using u)) (fun _ => id)
    (fun y u => (List.mem_append.1 u).elim (fun u => .inr (by rcases hks y u with rfl | rfl; exacts [kd.1, kd.2])) .inl) (fun _ => .inl)
    (fun y u => (List.mem_append.1 u).imp_right fun u => let ⟨j, v⟩ := hns y u; ⟨i, j, o, at', bt, v⟩) (fun _ => .inl) fun _ => .inl) (h.stores_grown V rfl)
  obtain ⟨roots, dealt, bs, d, z, used, I, kn, T⟩ := dealt_batch' (w := w.grown i p N e) hG sd g A' at' (ran_step st) cp bt
  let b' : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (First.opened 0 t i).2 }, κ, x', sent, ab⟩
  have dep' : b'.proc.depth = 1 := depth_one _
  have ag : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ b = { b with proc.age := 1 } := by rw [aged, if_neg (by rw [dep]; simp)]
  have ag' : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x', sent, ab⟩ b' = { b' with proc.age := 1 } := by rw [aged, if_neg (by rw [dep']; simp)]
  refine ⟨.deal (bodyOf (First.opened 0 t i).1.1) ((places t i).map fun _ => 0) ((partners t i).map fun _ => 0), b', none, _, d, z, _, used, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, ⟨rfl, rfl⟩,
    fun k l => by rw [e', ag']; exact T _ k l ⟨rfl, rfl, rfl⟩ rfl, ?_⟩
  · rw [e', take, Hop.via_map]; exact rights_map _ (right_begin (admitted ok.2.1 ok.2.2.1 bt) bad rfl rfl)
  · rw [st, e']; exact if_neg (by rw [dep']; simp)
  · rw [e', ag, ag']; exact settled (o := o) h hi ok st V g at' I kn fun k => (k bt).elim
/-- The reply to round 1 of a key run. -/
theorem step_greet (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (nonces cts list own) :
    w.Steps i run (.inr (.give p (.greet nonces cts list own))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.proc.live ∧ a.proc.depth = 0 ∧ ¬ isBatch a.proc.t ∧ W.cts (bare a.proc.t) i own = some cts ∧
      list.row.getD ((ChosenMoves.placed a.proc.t (everyone a.proc.t)).idxOf i) 0 = list i
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    · exact (congrArg (lefts w.g i · w.s) (if_neg fun u => go ⟨a, hl, u.1, u.2.1, fun c => u.2.2.1 (First.batch_iff.1 c), u.2.2.2⟩)).trans rfl
    · have sh := ok.1.mended (i := i) w.B
      exact (congrArg (fun q : Acts G (Result G) => rights w.g (q.via _) w.σ) (if_neg fun u => go ⟨a, hl, by have := u.1; rwa [sh.2.2.1] at this, sh.public.1 ▸ u.2.1,
        fun c => u.2.2.1 (by rw [sh.2.2.1]; exact First.batch_iff.1 c), by have := u.2.2.2; rwa [sh.2.2.1] at this⟩)).trans (rights_pure ..)
  obtain ⟨a, hl, lv, d0, kb, rd⟩ := go
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · rw [hl] at u; cases u
  cases hl.symm.trans u
  obtain ⟨t, s, n, pt, κ, x, x', sent, ab, rfl, e', hd, ml⟩ := fresh_seat ok lv d0
  have take (x) : Seat.take i W ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ (w.S.desk i).armed (.greet nonces cts list own) =
      Seat.greet i W ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ nonces cts list own := if_pos ⟨rfl, rfl, fun c => kb (First.batch_iff.2 c), rd⟩
  let c₀ : Handed G := ⟨only (mates i t) cts, i, t, own⟩
  by_cases bad : list i ≠ base w.g (.hash (.part own)) ∨ nonces i ≠ n
  · refine Both.steps_shell (wd := .nothing) (b := ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x, sent, ab⟩) (y := none)
      (s' := { w.s with seen := [First.handed w.g c₀] ++ w.s.seen, took := List.ofFn c₀.of ++ w.s.took }) h hl hr ?_ fun A _ _ =>
      ⟨.nothing, ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x', sent, ab⟩, none, w.B, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_, by rw [e']; rfl, ⟨rfl, rfl⟩,
        fun _ _ => acts_pure .., by rw [e']; exact dropped h hi ok A.1 (true_handed _) fun c v u j => by cases List.mem_singleton.1 u; exact List.mem_ofFn.2 ⟨j, rfl⟩⟩
    · rw [take]; unfold Seat.greet
      rw [lefts_then _ ((runs_wish ..).trans (does_cts ..)), if_pos bad]; rfl
    · rw [e', take]; unfold Seat.greet
      rw [Common.via_bind, rights_then _ ((mock_wish ..).trans (rights_cell ..)), if_pos bad]; exact rights_pure ..
  push_neg at bad
  let rid := base w.g (.hash (.rid pt (rowBy t pt nonces).row)); let th := base w.g (.hash (.view rid list.common list.row))
  let l : Seen G := First.heard w.g (.view rid {} (listAmong (everyone t) list)) :: First.heard w.g (.rid t (rowBy t pt nonces)) :: First.handed w.g c₀ :: w.s.seen
  let s₁ : Mid G := { w.s with seen := l, took := List.ofFn c₀.of ++ w.s.took }
  let κ₁ := ringAfter W ab i t (context w.g t pt) κ sent cts
  let o : Origin G := ⟨t, ⟨i, s, th, rid, n⟩, κ₁, x, fun j => decide (j ∈ G.corrupt ∨ s₁.True i j (κ₁ j) rid), pt⟩
  have up : w.s.seen ⊆ l := fun _ u => .tail _ (.tail _ (.tail _ u))
  have nn : ∀ y v, (.inr (.inl y), v) ∈ l → (.inr (.inl y), v) ∈ w.s.seen := fun y v u => by simpa [l] using u
  have mi : i ∈ everyone t := ok.2.2.1
  have td : Tied W w.g l w.s.sends κ o o.x.th [] := .key (rowBy t pt nonces) (listAmong (everyone t) list) cts sent (own := own) (y := ab) (fun c => kb (First.batch_iff.2 c)) ⟨(if_pos mi).trans bad.2, rfl⟩
    (up ok.2.2.2.1) (.tail _ (.head _)) (.head _) (by rw [show listAmong (everyone t) list o.x.i = list i from if_pos mi, bad.1]; exact .tail _ (.tail _ (.head _))) ⟨(ml.1 kb).mono up, ml.2⟩ rfl
  have pre : Pre w l o := ⟨hi, mi, κ, hd, td⟩
  have rn : w.A o [] = First.opened (early w.g i rid + shift w.g w.K o) t i := by rw [Both.A, First.run_nil ok.2.1 mi, streams_key kb]
  intro A
  have A₁ : s₁.Good := by
    refine apart_before hl ?_ A
    rw [take]; unfold Seat.greet
    rw [lefts_then _ ((runs_wish ..).trans (does_cts ..)), if_neg (by simp [bad.1, bad.2, c₀]), lefts_then _ (lefts_hash ..), lefts_then _ (lefts_hash ..)]
    exact ⟨_, rfl⟩
  revert A
  have A' : l.Apart := A₁.1
  have sure {j} (hj : j ∉ G.corrupt) : o.sure j ↔ s₁.True i j (κ₁ j) rid := by simp [o, hj]
  have hint {j} (hj : j ∉ G.corrupt) : o.sure j ↔ s₁.Hint i j (κ₁ j) rid := (sure hj).trans (true_iff (o := o) (s := s₁) A' rfl up nn h pre hj A₁.2 rfl rfl)
  have kd := td.kind; rw [show isBatch o.t = false from Bool.eq_false_iff.2 kb] at kd
  have nw : κ₁.new = t.receivers := heldIn_new hd
  have role (y) (my : y ∈ w.s.roles) (e : y.1 = rid) : y.2 = κ₁.new := by
    obtain ⟨t', n', a, b⟩ := h.names.roles y my
    rw [e] at a
    have := (Hashed.rid.inj (A'.eq (up a) (show (.inl (.rid t (rowBy t pt nonces)), rid) ∈ l from .tail _ (.head _)))).1
    rw [b, nw, this]
  obtain ⟨s', ev, ⟨ks, tr, os, rs, rfl, hrs, hks, htr, hos⟩, seen', L⟩ := left_greet (g := w.g) (K := w.K) o (W := W) (κ₀ := κ) (sent := sent) (ab := ab) (cts := cts) (s := w.s) bad rfl rfl rfl
    ⟨rfl, fun c => c.elim (fun c => Bool.noConfusion (kd.1.unique A' ((h.names.kinds _ c).mono up))) fun ⟨y, my, e₁, e₂⟩ => e₂ (role y my e₁), fun j hj => (sure hj).symm⟩
  let b : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 }, κ₁, x, sent, ab⟩
  have dep : b.proc.depth = 1 := by show Proc.depth { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 } = 1; rw [rn]; exact depth_one _
  let N : Notes G := { notes w.s with seen := l, took := List.ofFn c₀.of ++ w.s.took, kinds := ks ++ w.s.kinds, truth := w.s.truth ++ tr, offs := os ++ w.s.offs, roles := rs ++ w.s.roles }
  refine Both.steps_shell (wd := .deal (w.msg o []) [] []) (b := b) (y := none) (s' := noted w.s N) h hl hr ?_ fun _ _ cp => ?_
  · rw [take]; refine L.trans ?_
    simp only [b, Both.msg, msgAt, show runAt W w.g w.K o [] = _ from rn]; rfl
  have st : stamp ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ b = some (t, rid, 0) := if_neg (by rw [dep]; simp)
  let e : Event (layered W) := .step i run (.inr (.give p (.greet nonces cts list own))) (spoke' i (.deal (w.msg o []) [] []) ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ b none) []
  have V : w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) := by
    refine ⟨up, fun _ => id, fun y c u => by show (w.s.truth ++ tr).lookup y = _; rw [List.lookup_append, u]; rfl, List.subset_append_right .., fun k y off ne u => ?_,
      later_step .., recs_placed _ _ _, A', true_three h.static.seen (true_heard _) (true_heard _) (true_handed _)⟩
    replace u : (w.s.truth ++ tr).lookup k = some y := u
    rw [List.lookup_append] at u
    rcases v : w.s.truth.lookup k with _ | y'
    · rw [v, Option.none_or] at u
      obtain ⟨j, hj, c, u⟩ := htr _ (First.mem_of_lookup u)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
      exact ((sure hj).1 c).elim (fun c => by cases v.symm.trans c) fun c => c.2.1 off
    · rw [v] at u; exact ne (v.trans u)
  have at' : (w.grown i p N e).At i o o.x.th [] := by
    refine ⟨rfl, hi, ok.2.1, mi, ⟨κ, holds_ext V hd, td⟩, fun j => ?_⟩
    by_cases hj : j ∈ G.corrupt
    · exact (if_pos (.inr hj)).mpr (decide_eq_true (.inl hj))
    refine (if_neg fun u => u.elim kb hj).mpr ?_
    have := seen' j hj
    by_cases c : o.sure j
    · exact (if_pos c).mpr ((if_pos c).mp this)
    · exact (if_neg c).mpr ⟨(if_neg c).mp this, fun u => c ((ev.2.2 j hj).1 (.inl u))⟩
  have g : (w.grown i p N e).Inv (m + 1) := h.grow V (h.names_ext V rfl rfl (fun c v u => ?_) (List.subset_append_right ..)
    (fun y u => (List.mem_append.1 u).elim (fun u => .inr (by rw [hks y u]; exact kd.1)) .inl)
    (fun y u => (List.mem_append.1 u).elim (fun u => .inr (by rw [hrs y u]; exact ⟨t, _, .tail _ (.head _), nw⟩)) .inl) (fun _ => .inl)
    (fun y u => (List.mem_append.1 u).imp_right fun u => let ⟨j, hj, c, v⟩ := htr y u; ⟨i, j, o, at', kb, hj, v, (hint hj).1 c⟩)
    fun y u => (List.mem_append.1 u).elim (fun u => let ⟨j, hj, c, v⟩ := hos y u; .inr ⟨i, j, o, at', kb, hj, v, fun _ u => c ((hint hj).2 u)⟩) .inl) (h.stores_grown V rfl)
  swap
  · simp only [N, l, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, Sum.inr.injEq] at u
    exact u.elim (fun u => .inr fun j => List.mem_append_left _ (List.mem_ofFn.2 ⟨j, by rw [Sum.inl.inj u.1]⟩)) .inl
  obtain ⟨roots, dealt, bs, d, z, used, I, kn, T⟩ := dealt_key' (w := w.grown i p N e) hG sd g A' at' (ran_step st) cp kb
  let b' : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (First.opened (shift w.g w.K o) t i).2 }, κ₁, x', sent, ab⟩
  have dep' : b'.proc.depth = 1 := depth_one _
  have ag : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent, ab⟩ b = { b with proc.age := 1 } := by rw [aged, if_neg (by rw [dep]; simp)]
  have ag' : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x', sent, ab⟩ b' = { b' with proc.age := 1 } := by rw [aged, if_neg (by rw [dep']; simp)]
  refine ⟨.deal (bodyOf (First.opened (shift w.g w.K o) t i).1.1) [] [], b', none, _, d, z, _, used, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, ⟨rfl, rfl⟩,
    fun k l => by rw [e', ag']; exact T _ k l rfl rfl rfl, ?_⟩
  · rw [e', take]
    refine right_greet (o := o) (nonces := nonces) h.static.shown bad rfl rfl rfl fun j hj => ?_
    rw [rights_truth (s := s₁) A' rfl up nn h pre (.tail _ (.head _)) rfl hj, show decide _ = o.sure j from Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (hint hj).symm)]
  · rw [st, e']; exact if_neg (by rw [dep']; simp)
  · rw [e', ag, ag']; exact settled (o := o) h hi ok st V g at' I kn fun _ => rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
