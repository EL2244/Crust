import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFirstF
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open Both _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_at lookup_ne)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
namespace First

/-- A live process that has taken no reply is as its start left it, and so is its shadow. -/
theorem fresh_seat {a a'} (ok : w.ProcOk i a a') (lv : a.proc.live) (d0 : a.proc.depth = 0) : ∃ t s n pt κ x x' sent,
    a = ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ ∧ w.B.mended i a' = ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x', sent⟩ ∧
    heldIn W (w.S.desk i).named i t pt = some (x, κ) := by
  obtain ⟨e, hd⟩ : a.proc = { t := a.proc.t, source := a.proc.source, nonce := a.proc.nonce, parts := a.proc.parts } ∧ heldIn W (w.S.desk i).named i a.proc.t a.proc.parts = some (a.share, a.ring) := by
    refine (ok.2.2.2.2.2 lv).resolve_right fun ⟨o, H, _, _, _, a₁, _, _, _, _, k⟩ => ?_
    have : a.proc.memory.batch.isSome := k.elim (fun k => k.1 ▸ (k.2.1.stage a₁.2.2.1 a₁.mem).2.2.2.2.1) fun ⟨_, _, _, e, b, _, e', _⟩ => by
      rw [e]; exact (owned_at a₁.2.2.1 a₁.mem).batched (k := 0) (by rw [e']; rfl)
    simp [Proc.depth, this] at d0
  obtain ⟨e₁, e₂, e₃, sb, sp⟩ := ok.1.mended (i := i) w.B
  refine ⟨_, _, _, _, a.ring, a.share, (w.B.mended i a').share, a.sent, by rw [← e], ?_, hd⟩
  have : (w.B.mended i a').proc.memory = {} := by
    generalize (w.B.mended i a').proc.memory = μ at sb sp
    rw [e] at sb sp
    obtain ⟨b, ph⟩ := μ
    obtain ⟨-, rfl⟩ | ⟨_, _, u, -⟩ := sb
    · exact congrArg _ (funext fun k => ((sp k).resolve_right fun ⟨_, _, u, _⟩ => nomatch u).2)
    · cases u
  generalize w.B.mended i a' = c at e₁ e₂ e₃ this
  obtain ⟨q, κ, x, st⟩ := c
  dsimp only at e₁ e₂ e₃ this
  rw [e₁, e₂, e₃, this, e]
/-- The reply fails a test, and the process drops. -/
theorem dropped (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) {t s n pt κ x x' sent a' new y} (ok : w.ProcOk i ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ a')
    (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inl c), v) ∉ new) :
    let b : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x, sent⟩; let b' : Seat G := { b with share := x' }
    let e : Event (layered W) := .step i run y {} []; let s' : Mid G := { w.s with seen := new ++ w.s.seen }
    Both.Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (Both.placed (w.S.desk i) p (some b))⟩, s',
      shell { w.B with chest := s'.toChest } (w.booked i p b' s'.toChest).desk (w.B.log.add e), w.d, w.z, w.u, w.used, w.fedX, w.opened, w.K⟩ m := by
  intro b b' e s'
  obtain ⟨V, g⟩ := (h.mono (Nat.le_succ m)).grow_hashed (i := i) (p := p) (run := run) (x := y) (y := {}) A tr no rfl
  have := g.seat (p := p) (a := b) (a' := b') A hi ⟨⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, ok.2.1, ok.2.2.1, V.seen ok.2.2.2.1, ok.2.2.2.2.1, nofun⟩
    fun _ _ _ _ _ _ _ _ _ _ => nofun
  rw [seated_grown h.static.log] at this; exact this
/-- The process has sent its message of round 2. -/
theorem settled (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) {o : Origin G} {N x y sent a' κ₀ x' σ roots dealt bs d z u used}
    (ok : w.ProcOk i ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts }, κ₀, o.share, sent⟩ a') (mk : y.mark = some (o.t, o.x.rid, 0)) :
    let e : Event (layered W) := .step i run x y []; let w₀ := w.grown i p N e
    let w' := w₀.richer roots dealt bs (((o.x.th, i), w.msg o []) :: w.B.said) d z u used
    let b : Seat G := ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, parts := o.parts, rid := o.x.rid, first := o.x.th, th := o.x.th, memory := (w.A o []).2, age := 1 }, o.ring, o.share, sent⟩
    let b' : Seat G := { b with proc.memory := (opened σ o.t i).2, share := x' }
    w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) → w₀.Inv (m + 1) → w₀.At i o o.x.th [] → w'.Inv m → w'.Known o →
    (¬ isBatch o.t → σ = shift w.K o) →
    Both.Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (Both.placed (w.S.desk i) p (some b))⟩, noted w.s N,
      shell w'.B (w.booked i p b' (noted w.s N).toChest).desk (w.B.log.add e), d, z, u, used, w.fedX, w.opened, w.K⟩ m := by
  intro e w₀ w' b b' V g a I kn sg
  obtain rfl := a.1
  have A := V.apart
  have rn : w.A o [] = opened (streams w.g w.K o) o.t o.x.i := First.run_nil a.2.2.1 a.mem
  have fc := opened_facts (t := o.t) (i := o.x.i) (streams w.g w.K o)
  have mark : ages (w.S.log.add e) o.x.i o.x.rid = 0 :: ages w.S.log o.x.i o.x.rid := by
    obtain ⟨wd, c, mk', st, nm, tu⟩ := y; cases mk; exact ages_step ..
  have := I.seat (p := p) (a := b) (a' := b') A hi ⟨⟨rfl, rfl, rfl, by show Shade (w.A o []).2 _; rw [rn]; exact opened_shade ..⟩, ok.2.1, ok.2.2.1, V.seen ok.2.2.2.1,
      fun j u => V.sends (ok.2.2.2.2.1 j u), fun _ => .inr ⟨o, [], ⟨rfl, rfl, rfl⟩, rfl, fun k c u => ((opened_facts σ).2.2.2 c u).trans (sg k), a, nofun, kn, rfl,
      fun k u => by cases Nat.lt_one_iff.1 u; exact mark ▸ .head _, .inl ⟨rfl, sent_nil a.2.2.1 a.mem, rfl, fun _ => lookup_at, nofun, ?_,
        fun _ _ => by show ¬ commits (w.A o []).2; rw [rn]; exact fc.2.1, fun _ _ => Nat.zero_lt_succ 3⟩⟩⟩
    fun v₀ o' th' H c ts msg bg sd' ln _ _ er lt => ?_
  · simp only [w', w₀, seated, grown, Both.ext, update_self, update_idem] at this
    rw [← h.static.log]; exact this
  · show o.x.i ∈ tagging o.t 1
    by_cases bt : isBatch o.t
    · rw [Core.tagging_batch bt, taggers, if_neg (by decide)]; exact Core.everyone_batch bt ▸ a.mem
    · rw [tagging_early bt (by decide)]; exact a.mem
  have ne : (v₀, o.x.i) ≠ (o.x.th, o.x.i) := fun u => by cases u; exact a.ne_led A bg.2.2.2.2.2.2.2 .first
  have old : (w.B.said.lookup (v₀, o.x.i)).isSome := (lookup_ne ne).symm ▸ sd'
  have bg' : w.Began o.x.i v₀ o' th' H c ts msg := h.began_old V old ⟨bg.1, bg.2.1, bg.2.2.1, bg.2.2.2.1, g.known A bg.1 bg.2.2.2.2.2.2.2 old, bg.2.2.2.2.2⟩
  have := (h.phases.opened _ _ _ _ _ _ _ _ bg' old).2.2.2.2.2.2.1 0 (Nat.succ_pos _)
  have er : o'.x.rid = o.x.rid := er.symm
  rw [er] at this ln
  exact ((List.nodup_cons.1 (mark ▸ ln : (0 :: ages w.S.log o.x.i o.x.rid).Nodup)).1 this).elim
theorem true_three {g : Fix G} {a b c} {l : Seen G} {n} (h : True' g l n) (ha : True' g [a] []) (hb : True' g [b] []) (hc : True' g [c] []) : True' g (a :: b :: c :: l) n :=
  ⟨fun y u => by
    simp only [List.mem_cons] at u; rcases u with rfl | rfl | rfl | u
    exacts [ha.1 _ (.head _), hb.1 _ (.head _), hc.1 _ (.head _), h.1 y u], h.2⟩
theorem true_heard {g : Fix G} (x) : True' g [heard g x] [] := ⟨fun y u => by rw [List.mem_singleton.1 u]; rfl, nofun⟩
theorem true_handed {g : Fix G} (x) : True' g [handed g x] [] := ⟨fun y u => by rw [List.mem_singleton.1 u]; rfl, nofun⟩
theorem depth_one {t s n pt rid th} (y : Streams G) : ({ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (opened y t i).2 } : Proc G).depth = 1 :=
  if_pos (opened_facts y).2.2.1
/-- What holds of the service after the step holds after the run of the process. -/
theorem left_state {a x} (hl : (w.S.desk i).procs p = some a) : (w.left i (.inr (.give p x))).2 = (lefts W w.g i (a.take W i (w.S.desk i).armed x) w.s).2 := by
  rcases v : lefts W w.g i (a.take W i (w.S.desk i).armed x) w.s with ⟨_ | ⟨wd, b, y⟩, s'⟩
  · rw [left_none hl v]
  · rw [left_some hl v]
theorem calm_of (h : w.Inv m) (hi : i ∉ G.corrupt) : Calm i w.s := ⟨h.static.fallen, hi, h.names.veiled, h.names.unlocked⟩
/-- The logs after round 2 are wider. -/
theorem wider_of (h : w.Inv m) {N : Notes G} {x y c₁ c₂ c₃} (e₁ : N.seen = c₁ :: c₂ :: c₃ :: w.s.seen) (e₂ : N.sends = w.s.sends) (e₃ : N.sources = w.s.vault.sources)
    (e₄ : N.ring.made = w.s.ring.made) (e₅ : w.s.ring.tried ⊆ N.ring.tried) (ow : Onward { w.s with seen := N.seen } (noted w.s N)) (A : N.seen.Apart)
    (tr : True' w.g (c₁ :: c₂ :: c₃ :: w.s.seen) w.s.sends) (no : ∀ c v, (.inr (.inl c), v) ∈ c₁ :: c₂ :: c₃ :: w.s.seen → (.inr (.inl c), v) ∈ w.s.seen) (ft : Fits W w.g (noted w.s N) w.K) :
    w.Wider N (w.S.log.add (.step i run x y [])) (update w.S.desk i (Both.placed (w.S.desk i) p none)) :=
  have gr : Grows w.s.toChest (noted w.s N).toChest := { ow.1 with }
  ⟨e₁ ▸ fun _ u => .tail _ (.tail _ (.tail _ u)), e₂ ▸ List.Subset.refl _, gr.truth, gr.offs, fun k => gr.apart k.1 k.2, later_step .., recs_placed _ _ _, A, e₁ ▸ e₂ ▸ tr,
    fun k _ u => (gr.name (rid := k.1) (p := k.2) (.inl (Option.isSome_of_eq_some u))).trans u, gr.named, ow.2, e₄ ▸ List.Subset.refl _, e₅,
    fun _ _ _ _ en op => gr.unnoted en op, ft, fun j s v u => e₃ ▸ h.static.sources j s v (no _ _ (e₁ ▸ u)),
    fun k u => (Classical.em _).symm.elim .inr fun op => .inl (gr.name (rid := k.1) (p := k.2) (.inr op) ▸ u), gr.roles⟩
end First

/-- The reply to round 1 of a batch. -/
theorem step_first (hG : G.Ok) (_ : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (nonces list) : w.Steps i run (.inr (.give p (.layer (.first nonces list)))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ isBatch a.proc.t ∧ a.proc.live ∧ a.proc.depth = 0
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    · simp only [Seat.take, Proc.take]; split_ifs with b u v
      exacts [(go ⟨a, hl, First.batch_iff.2 b, u, v⟩).elim, rfl, rfl, rfl]
    · have sh := ok.1.mended (i := i) w.B
      simp only [Seat.take, Proc.take, h.static.chest]; split_ifs with b u v
      exacts [(go ⟨a, hl, by rw [sh.2.2.1] at b; exact First.batch_iff.2 b, by rw [sh.2.2.1] at u; exact u, sh.public.1 ▸ v⟩).elim, rights_pure .., rights_pure .., rights_pure ..]
  obtain ⟨a, hl, bt, lv, d0⟩ := go
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · rw [hl] at u; cases u
  cases hl.symm.trans u
  obtain ⟨t, s, n, pt, κ, x, x', sent, rfl, e', hd⟩ := fresh_seat ok lv d0
  have take (x) : Seat.take W i ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ (w.S.desk i).armed (.layer (.first nonces list)) =
      Option.map (fun y => (y.1, ⟨y.2, κ, x, sent⟩, none)) <$> old κ (Proc.begin { t := t, source := s, nonce := n, parts := pt } i (formOf W) ((keyIn t).toList.map (i, ·, x)) nonces list) :=
    if_pos (First.batch_iff.1 bt)
  by_cases bad : list i ≠ base w.g (.hash (.part [])) ∨ nonces i ≠ n
  · refine Both.steps_shell (wd := .nothing) (b := ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x, sent⟩) (y := none)
      (s' := { w.s with seen := [First.heard w.g (.part 0 0 ⟨none, none, i, []⟩)] ++ w.s.seen }) h hl hr ?_ fun A _ _ _ _ =>
      ⟨.nothing, ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x', sent⟩, none, _, w.d, w.z, w.u, w.used, w.fedX, w.opened, ?_, by rw [e']; rfl, ⟨rfl, rfl⟩,
        fun _ _ => acts_pure .., by rw [e']; exact dropped h hi ok A.1 (true_heard _) fun _ _ u => nomatch List.mem_singleton.1 u⟩
    · rw [take, lefts, runs_map]; unfold Proc.begin
      rw [old_bind, show runs W w.g true true true i _ w.s = _ from lefts_then _ (lefts_hash ..), if_pos (by exact bad)]; rfl
    · rw [e', take, h.static.chest]; unfold Proc.begin
      refine mocks_map (a := some (Word.nothing, ({ t := t, source := s, nonce := n, parts := pt, live := false } : Proc G))) _ ?_
      rw [old_bind, old_want, mocks_then _ (mocks_hash ..), if_pos (by exact bad)]; exact rights_pure ..
  push Not at bad
  let rid := base w.g (.hash (.rid pt (rowOf t.parties pt nonces).row)); let th := base w.g (.hash (.view rid list.common list.row))
  let o : Origin G := ⟨t, ⟨i, s, th, rid, n⟩, κ, x, fun _ => true, pt⟩
  let l : Seen G := First.heard w.g (.view rid {} (listAmong t.parties list)) :: First.heard w.g (.rid t (rowOf t.parties pt nonces)) :: First.heard w.g (.part 0 0 ⟨none, none, i, []⟩) :: w.s.seen
  have up : w.s.seen ⊆ l := fun _ u => .tail _ (.tail _ (.tail _ u))
  have mp : i ∈ t.parties := Core.everyone_batch bt ▸ ok.2.2.1
  have td : Tied w.g l w.s.sends κ o o.x.th [] := .batch (rowOf t.parties pt nonces) (listAmong t.parties list) (First.batch_iff.1 bt) rfl ⟨(if_pos mp).trans bad.2, rfl⟩
    (up ok.2.2.2.1) (.tail _ (.head _)) (.head _)
  have rn : w.A o [] = First.opened (OnBytes.Core.streams (seenBy w.g w.K i κ) noKeys i rid) t i := by rw [Both.A, First.run_nil ok.2.1 ok.2.2.1, streams_batch bt]
  intro A cl ft
  have A₀ := A; have fn : First.Fine W w.g w.K _ := ⟨ft, cl⟩
  rw [left_state hl, take] at A₀ fn
  have A' : l.Apart := by
    rw [map_eq_pure_bind] at A₀; unfold Proc.begin at A₀
    rw [old_bind, LawfulMonad.bind_assoc, lefts_then _ (lefts_hash ..), if_neg (by simp [bad.1, bad.2, Hashed.raw]), old_bind, LawfulMonad.bind_assoc, lefts_then _ (lefts_hash ..),
      old_bind, LawfulMonad.bind_assoc, lefts_then _ (lefts_hash ..)] at A₀
    exact (apart_runs i _ _ A₀).1
  have ks₀ := keyed_start (o := o) A' up h ⟨hi, ok.2.2.1, κ, hd, td⟩ bt
  obtain ⟨s', ⟨pre, ks, ns, rs, rfl, hks, hns⟩, ow, lg, L, R⟩ := both_begin (g := w.g) (K := w.K) (κ := κ) (s := w.s) (u := s) (b := w.B) (σ := w.σ)
    ((heldIn_new hd).trans (by obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 bt; rw [show t = _ from e]; rfl)) (admitted (share := x) ok.2.1 ok.2.2.1 bt) (admitted (share := x') ok.2.1 ok.2.2.1 bt) bad rfl rfl (calm_of h hi) ks₀ (by rw [lefts, runs_map] at fn; exact fn)
  revert A cl ft
  let b : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 }, κ, x, sent⟩
  have dep : b.proc.depth = 1 := by show Proc.depth { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 } = 1; rw [rn]; exact depth_one _
  let wd : Word G := .deal (w.msg o []) ((places t i).map fun c => base w.g (.bindSeed (seeds w.g o.x c) n (G.point i) c))
    ((partners t i).map fun j => base w.g (.bindKey (rk w.g w.K i κ rid j) rid (nums none ∅ (pairOf i j).1 (pairOf i j).2)))
  let N : Notes G := { notes w.s with seen := l, kinds := ks ++ w.s.kinds, names := w.s.names ++ ns, rks := rs ++ w.s.rks }
  refine Both.steps_shell (wd := wd) (b := b) (y := none) (s' := noted w.s N) h hl hr ?_ fun _ cl ft _ _ => ?_
  · rw [take, lefts, runs_map, show runs W w.g true true true i _ w.s = _ from L]
    simp only [wd, b, Both.msg, msgAt, show runAt W w.g w.K o [] = _ from rn]; rfl
  have st : stamp ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ b = some (t, rid, 0) := if_neg (by rw [dep]; simp)
  let e : Event (layered W) := .step i run (.inr (.give p (.layer (.first nonces list)))) (spoke' wd ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ b none) []
  have V : w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) := wider_of h rfl rfl rfl rfl (List.Subset.refl _) ow A'
    (true_three h.static.seen (true_heard _) (true_heard _) (true_heard _)) (fun c v u => by simpa using u) ft
  have at' : (w.grown i p N e).At i o o.x.th [] :=
    ⟨rfl, hi, ok.2.1, ok.2.2.1, ⟨κ, holds_ext V hd, td⟩, fun j => ⟨pre.2.2.1 j, (if_pos bt).mpr ⟨rfl, lg j⟩⟩⟩
  have kd := td.kind; rw [show isBatch o.t = true from bt] at kd
  have g : (w.grown i p N e).Inv (m + 1) := h.grow V (h.names_ext V rfl rfl h.names.single (fun _ => .inl)
    (fun y u => (List.mem_append.1 u).elim (fun u => .inr (by rcases hks y u with rfl | rfl; exacts [kd.1, kd.2])) .inl) (fun _ => .inl)
    (fun y u => (List.mem_append.1 u).imp_right fun u => let ⟨j, v⟩ := hns y u; ⟨i, j, o, at', bt, v⟩) (fun _ => .inl) fun _ => .inl) (h.stores_grown V rfl)
  obtain ⟨roots, dealt, bs, d, z, u, used, I, kn, T⟩ := dealt_batch' (w := w.grown i p N e) hG g A' at' (ran_step st) cl bt
  let b' : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (First.opened 0 t i).2 }, κ, x', sent⟩
  have dep' : b'.proc.depth = 1 := depth_one _
  have ag : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ b = { b with proc.age := 1 } := by rw [aged, if_neg (by rw [dep]; simp)]
  have ag' : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x', sent⟩ b' = { b' with proc.age := 1 } := by rw [aged, if_neg (by rw [dep']; simp)]
  refine ⟨.deal (bodyOf (First.opened 0 t i).1.1) ((places t i).map fun _ => 0) ((partners t i).map fun _ => 0), b', none, _, d, z, u, used, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩,
    fun k l => by rw [e', ag']; exact T _ k l ⟨rfl, rfl, rfl⟩ rfl, ?_⟩
  · rw [e', take, h.static.chest]; exact mocks_map _ R
  · rw [st, e']; exact if_neg (by rw [dep']; simp)
  · rw [e', ag, ag']; exact settled (o := o) h hi ok st V g at' I kn fun k => (k bt).elim
/-- The reply to round 1 of a key run. -/
theorem step_greet (hG : G.Ok) (_ : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (nonces cts list own) :
    w.Steps i run (.inr (.give p (.greet nonces cts list own))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.proc.live ∧ a.proc.depth = 0 ∧ ¬ isBatch a.proc.t ∧ W.cts (bare a.proc.t) i own = some cts ∧
      list.row.getD ((Moves.placed a.proc.t (everyone a.proc.t)).idxOf i) 0 = list i
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    · exact (congrArg (lefts W w.g i · w.s) (if_neg fun u => go ⟨a, hl, u.1, u.2.1, fun c => u.2.2.1 (First.batch_iff.1 c), u.2.2.2⟩)).trans rfl
    · have sh := ok.1.mended (i := i) w.B
      dsimp only; rw [h.static.chest]
      exact (congrArg (fun q : Acts G (Result G) => mocks w.g w.B i q _ w.σ) (if_neg fun u => go ⟨a, hl, by have := u.1; rwa [sh.2.2.1] at this, sh.public.1 ▸ u.2.1,
        fun c => u.2.2.1 (by rw [sh.2.2.1]; exact First.batch_iff.1 c), by have := u.2.2.2; rwa [sh.2.2.1] at this⟩)).trans (rights_pure ..)
  obtain ⟨a, hl, lv, d0, kb, rd⟩ := go
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · rw [hl] at u; cases u
  cases hl.symm.trans u
  obtain ⟨t, s, n, pt, κ, x, x', sent, rfl, e', hd⟩ := fresh_seat ok lv d0
  have take (x) : Seat.take W i ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ (w.S.desk i).armed (.greet nonces cts list own) =
      Seat.greet W i ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ nonces cts list own := if_pos ⟨rfl, rfl, fun c => kb (First.batch_iff.2 c), rd⟩
  let c₀ : Handed G := ⟨only (mates i t) cts, i, t, own⟩
  by_cases bad : list i ≠ base w.g (.hash (.part own)) ∨ nonces i ≠ n
  · refine Both.steps_shell (wd := .nothing) (b := ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x, sent⟩) (y := none)
      (s' := { w.s with seen := [First.handed w.g c₀] ++ w.s.seen }) h hl hr ?_ fun A _ _ _ _ =>
      ⟨.nothing, ⟨{ t := t, source := s, nonce := n, parts := pt, live := false }, κ, x', sent⟩, none, _, w.d, w.z, w.u, w.used, w.fedX, w.opened, ?_, by rw [e']; rfl, ⟨rfl, rfl⟩,
        fun _ _ => acts_pure .., by rw [e']; exact dropped h hi ok A.1 (true_handed _) fun _ _ u => nomatch List.mem_singleton.1 u⟩
    · rw [take]; unfold Seat.greet
      rw [lefts_then _ ((runs_wish ..).trans (does_cts ..)), if_pos bad]; rfl
    · rw [e', take, h.static.chest]; unfold Seat.greet
      rw [mocks_then _ (mocks_cts ..), if_pos bad]; exact rights_pure ..
  push Not at bad
  let rid := base w.g (.hash (.rid pt (rowBy t pt nonces).row)); let th := base w.g (.hash (.view rid list.common list.row))
  let l : Seen G := First.heard w.g (.view rid {} (listAmong (everyone t) list)) :: First.heard w.g (.rid t (rowBy t pt nonces)) :: First.handed w.g c₀ :: w.s.seen
  let s₁ : Mid G := { w.s with seen := l }
  let κ₁ := ringAfter i t (context w.g t pt) κ sent cts
  have up : w.s.seen ⊆ l := fun _ u => .tail _ (.tail _ (.tail _ u))
  have mi : i ∈ everyone t := ok.2.2.1
  have mr : (.inl (.rid t (rowBy t pt nonces)), rid) ∈ l := .tail _ (.head _)
  have td (f) : Tied w.g l w.s.sends κ ⟨t, ⟨i, s, th, rid, n⟩, κ₁, x, f, pt⟩ th [] :=
    .key (o := ⟨t, ⟨i, s, th, rid, n⟩, κ₁, x, f, pt⟩) (rowBy t pt nonces) (listAmong (everyone t) list) cts sent (own := own) (fun c => kb (First.batch_iff.2 c)) ⟨(if_pos mi).trans bad.2, rfl⟩
      (up ok.2.2.2.1) mr (.head _) (by rw [show listAmong (everyone t) list i = list i from if_pos mi, bad.1]; exact .tail _ (.tail _ (.head _))) ok.2.2.2.2.1 rfl
  intro A cl ft
  have A₀ := A; have fn : First.Fine W w.g w.K _ := ⟨ft, cl⟩
  rw [left_state hl, take] at A₀ fn
  have A' : l.Apart := by
    unfold Seat.greet at A₀
    rw [lefts_then _ ((runs_wish ..).trans (does_cts ..)), if_neg (by simp [bad.1, bad.2]), lefts_then _ (lefts_hash ..), lefts_then _ (lefts_hash ..)] at A₀
    exact (apart_runs i _ _ A₀).1
  have kd := (td 0).kind; rw [show isBatch t = false from Bool.eq_false_iff.2 kb] at kd
  have no (c : Kind w.s.seen rid false) : False := Bool.noConfusion (kd.1.unique A' (c.mono up))
  have nw : κ₁.new = t.receivers := heldIn_new hd
  have role (y) (my : y ∈ w.s.roles) (e : y.1 = rid) : y.2 = κ₁.new := by
    obtain ⟨t', n', a, b⟩ := h.names.roles y my
    rw [e] at a; rw [b, nw, (Hashed.rid.inj (A'.eq (up a) mr)).1]
  have ins := Pre.inside (o := ⟨t, ⟨i, s, th, rid, n⟩, κ₁, x, 0, pt⟩) h ⟨hi, mi, κ, hd, td 0⟩ ok.2.1
  obtain ⟨s', ⟨-, od, -, ks, nm, tt, tr, os, rl, rs, rfl, ⟨hks, hrs⟩, htr, hos⟩, ow, jd, L, R⟩ := both_greet (g := w.g) (K := w.K) (κ := κ₁) (κ₀ := κ) (x := x) (x' := x') (sent := sent)
    (cts := cts) (s := w.s) (u := s) (b := w.B) (σ := w.σ) bad rfl rfl rfl (calm_of h hi) h.static.chest h.static.stock (fun _ _ op => (h.names.refs ..).trans (if_pos op)) ins
    ⟨⟨fun c => no (h.names.kinds _ c), role⟩, ⟨h.names.single, fun z v => (h.names.named z v).2⟩, fun _ => rfl, [], [], [], [], [], [], [], by simp, ⟨nofun, nofun⟩, nofun, nofun⟩ fn
  revert A cl ft
  let N : Notes G := { notes w.s with
    seen := l, kinds := ks ++ w.s.kinds, named := w.s.named ++ nm, ring.tried := w.s.ring.tried ++ tt, truth := w.s.truth ++ tr, offs := os ++ w.s.offs
    roles := rl ++ w.s.roles, rks := rs ++ w.s.rks }
  let o : Origin G := ⟨t, ⟨i, s, th, rid, n⟩, κ₁, x, fun j => decide (¬ (noted w.s N).toChest.Noted i j (κ₁ j) rid ∨ N.truth.lookup (rid, pairOf i j) = some (κ₁ j)), pt⟩
  have pre : Pre w l o := ⟨hi, mi, κ, hd, td _⟩
  have rn : w.A o [] = First.opened (fun j => w.K.real i j (κ₁ j) rid) t i := by rw [Both.A, First.run_nil ok.2.1 mi, streams_real kb]
  let b : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 }, κ₁, x, sent⟩
  have dep : b.proc.depth = 1 := by show Proc.depth { t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (w.A o []).2 } = 1; rw [rn]; exact depth_one _
  refine Both.steps_shell (wd := .deal (w.msg o []) [] []) (b := b) (y := none) (s' := noted w.s N) h hl hr ?_ fun _ _ ft _ _ => ?_
  · rw [take]; refine L.trans ?_
    simp only [b, Both.msg, msgAt, show runAt W w.g w.K o [] = _ from rn]; rfl
  have st : stamp ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ b = some (t, rid, 0) := if_neg (by rw [dep]; simp)
  let e : Event (layered W) := .step i run (.inr (.give p (.greet nonces cts list own))) (spoke' (.deal (w.msg o []) [] []) ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ b none) []
  have V : w.Wider N (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) := wider_of h rfl rfl rfl rfl (List.subset_append_left ..) ow A'
    (true_three h.static.seen (true_heard _) (true_heard _) (true_handed _)) (fun c v u => by simpa using u) ft
  have at' : (w.grown i p N e).At i o o.x.th [] := by
    refine ⟨rfl, hi, ok.2.1, mi, ⟨κ, holds_ext V hd, td _⟩, fun j => ⟨(jd j).1, (if_neg kb).mpr ⟨⟨(jd j).2.1, ins j⟩, ?_⟩⟩⟩
    by_cases c : (noted w.s N).toChest.Noted i j (κ₁ j) rid
    · exact (if_pos c).mpr (decide_eq_true_iff.trans (or_iff_right (not_not.2 c)))
    · exact (if_neg c).mpr ⟨decide_eq_true (.inl c), (jd j).2.2.resolve_left c⟩
  have cm := (calm_runs (W := W) (g := w.g) (K := w.K) (Seat.greet W i ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ nonces cts list own) (calm_of h hi)).1
  rw [L] at cm
  have g : (w.grown i p N e).Inv (m + 1) := h.grow V (h.names_ext V rfl rfl od.1 (fun z v => .inr ⟨cm.2.2.1 z v, od.2 z v⟩)
    (fun y u => (List.mem_append.1 u).elim (fun u => .inr (by rw [hks y u]; exact kd.1)) .inl)
    (fun y u => (List.mem_append.1 u).elim (fun u => .inr (by rw [hrs y u]; exact ⟨t, _, mr, nw⟩)) .inl) (fun _ => .inl)
    (fun y u => (List.mem_append.1 u).elim .inl fun u => (htr y u).imp_right fun ⟨j, hj, v, c⟩ => ⟨i, j, o, at', kb, hj, v, c⟩)
    fun y u => (List.mem_append.1 u).elim (fun u => (hos y u).imp_right fun ⟨j, hj, v, c⟩ => ⟨i, j, o, at', kb, hj, v, fun _ =>
      c.elim id fun ⟨_, ne, q⟩ => no_hint (o := o) (s := s₁) A' rfl up h pre hj ne q⟩) .inl) (h.stores_grown V rfl)
  obtain ⟨roots, dealt, bs, d, z, u, used, I, kn, T⟩ := dealt_key' (w := w.grown i p N e) hG g A' at' (ran_step st) kb
  let b' : Seat G := ⟨{ t := t, source := s, nonce := n, parts := pt, rid := rid, first := th, th := th, memory := (First.opened (shift w.K o) t i).2 }, κ₁, x', sent⟩
  have dep' : b'.proc.depth = 1 := depth_one _
  have ag : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x, sent⟩ b = { b with proc.age := 1 } := by rw [aged, if_neg (by rw [dep]; simp)]
  have ag' : aged ⟨{ t := t, source := s, nonce := n, parts := pt }, κ, x', sent⟩ b' = { b' with proc.age := 1 } := by rw [aged, if_neg (by rw [dep']; simp)]
  refine ⟨.deal (bodyOf (First.opened (shift w.K o) t i).1.1) [] [], b', none, _, d, z, u, used, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩,
    fun k l => by rw [e', ag']; exact T _ k l rfl rfl rfl, ?_⟩
  · rw [e', take, h.static.chest]; exact R
  · rw [st, e']; exact if_neg (by rw [dep']; simp)
  · rw [e', ag, ag']; exact settled (o := o) h hi ok st V g at' I kn fun _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
