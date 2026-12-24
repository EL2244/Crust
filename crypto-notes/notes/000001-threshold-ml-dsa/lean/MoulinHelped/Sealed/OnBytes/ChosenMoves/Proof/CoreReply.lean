import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreReplyB
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
open MoulinHelped.Sealed.OnBytes.Core (took' lastIn partOf echoIn)
open Both

theorem take_idle {b : Seat G} (n : ¬ (b.proc.live ∧ b.proc.waits)) (armed r handed tags sum list ob) :
    b.take i W armed (.layer (.reply r handed tags sum list ob)) = pure none := by
  have e (l) : b.proc.take i (formOf W) l armed (.reply r handed tags sum list ob) = pure none := by
    by_cases u : b.proc.live
    exacts [(if_neg (not_not.2 u)).trans (if_neg fun v => n ⟨u, v⟩), if_pos u]
  unfold Seat.take; dsimp only; rw [e, if_neg n]; split_ifs <;> rfl
/-- The bytes of the message after a reply. -/
theorem bytes_eq {a : Seat G} {o : Origin G} {H : Path G} {r handed th b u} {τ : Party G → Mac} (fo : Follows i o a) (at' : w.At i o a.proc.th H)
    (ps : a.proc.past = H.map (·.1)) {H'} (eH : H' = (r, handed, th) :: H) (eb : (w.A o H').1.1 = .sent b) (hu : isBatch o.t → u = seeds w.g o.x)
    (e : τ = tagsOn W w.g w.K i o.ring th (faceOf (w.A o H').2 0) b) :
    (took' a.proc th r (w.A o H').2).bytes i (formOf W) b u τ = bytesAt W w.g w.K o H' th := by
  have sn : w.Sent o H' := ⟨b, eb⟩
  have st := Core.Sent.stage at'.2.2.1 at'.mem sn
  have em : wordAt W w.g w.K o H' = b := (sn.word at'.2.2.1 at'.mem).1.trans (congrArg bodyOf eb)
  have xi : o.x.i = i := at'.1
  have sd : (fun c : Fin 64 => (b.seeds c).map fun _ => u c) = fun c : Fin 64 => (b.seeds c).map fun _ => seeds w.g o.x c := by
    by_cases kb : isBatch o.t
    · rw [hu kb]
    · have := (((sent_key kb).1 sn).stage kb at'.2.2.1 at'.mem).2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [Both.A, run_key kb] at eb
      rw [show (keyRun w.g o (streams w.g w.K o) H').1.1 = _ from eb] at this
      exact funext fun c => by rw [show b.seeds c = none from this c]; rfl
  have bt (t : Task G) (l : List (Broadcast G)) (e₀ : t = o.t) (e : l = H'.map (·.1)) (v : Inner G) :
      List.ofFn (W.code t i l v) = List.ofFn (W.code o.t i (H'.map (·.1)) v) := by rw [e, e₀]
  unfold bytesAt Proc.bytes
  dsimp only
  rw [em, xi, ← sd, show OnBytes.Core.faceIn (runAt W w.g w.K o H').2 = faceOf (w.A o H').2 0 from if_neg st.2.2.2.1, ← e]
  exact bt a.proc.t (r :: a.proc.past) fo.1 (by rw [eH, ps]; rfl) _
theorem close_seen (g : Fix G) (κ l v S la y) (s : Mid G) : (does g true true true true i (.old κ (.close l v S la y)) s).2.seen = s.seen := by
  rw [does_close]; split_ifs
  exacts [rfl, closed_seen _]
theorem deposit_seen (g : Fix G) (κ rid v S) (s : Mid G) : (does g true true true true i (.old κ (.deposit rid v S)) s).2.seen = s.seen := by
  rw [does_deposit]; split_ifs <;> rfl
/-- A later reply of a batch or a key run. -/
theorem step_reply (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (r handed tags sum list ob) :
    w.Steps i run (.inr (.give p (.layer (.reply r handed tags sum list ob)))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.proc.live ∧ a.proc.waits
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sm := ok.1.mended (i := i) w.B
    have n : ¬ (a.proc.live ∧ a.proc.waits) := fun u => go ⟨a, hl, u⟩
    refine ⟨[], by rw [take_idle n]; rfl, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    dsimp only
    rw [take_idle (by rw [(sm.task (i := i)).2.2.2.2.1, sm.public.2.1]; exact n)]
    exact rights_pure ..
  obtain ⟨a, hl, lv, wt⟩ := go
  replace h := h.less
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨o, H, fo, es, sf, at', -, kn, ps, -, em, sn, age, dp, sp, gave, mem, -, old⟩ := ok.waiting lv wt
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆⟩ := sh.task (i := i)
  have dp' := sh.public.1
  have lv' : (w.B.mended i a').proc.live := t₅.trans lv
  have wt' : (w.B.mended i a').proc.waits := sh.public.2.1.trans wt
  have st := Core.Sent.stage at'.2.2.1 at'.mem sn
  have dead {b b' : Seat G} {new ks ev} (s : Shadow b b') (d : b.proc.live = false) (e₁ : b.proc.t = a.proc.t) (e₂ : b.proc.source = a.proc.source)
      (e₃ : b.proc.nonce = a.proc.nonce) (e₄ : b.sent = a.sent) (e₅ : b.proc.parts = a.proc.parts := by rfl) :
      (w.grown i p (kinded w.s new ks) ev).ProcOk i (aged a b) (aged (w.B.mended i a') b') :=
    ⟨(sh.aged s).1, by show b.proc.t.Ok; rw [e₁]; exact ok.2.1, by show i ∈ everyone b.proc.t; rw [e₁]; exact ok.2.2.1, by
      show (Sum.inr (.inl (i, b.proc.source)), b.proc.nonce) ∈ new ++ w.s.seen; rw [e₂, e₃]; exact List.mem_append_right _ ok.2.2.2.1, trivial,
      fun u => by cases d.symm.trans u⟩
  have due (A : w.s.seen.Apart) : dueIn w.g w.K w.B i (w.B.mended i a') sum ↔ dueOut w.g w.s i a sum := by
    unfold dueIn dueOut; dsimp only; rw [dp', t₁, t₂, sh.1]; split_ifs with c
    · rfl
    obtain ⟨o', H', a₁, -, -, -, -, -, fm⟩ := h.gave_at A at' (gave fun u => c (by rw [dp, u]; rfl))
    obtain ⟨rfl, -⟩ := At.same A h.static.seen at' a₁
    rw [h.out, dp, fo.1, fo.2.2]; exact (and_iff_right fm).symm
  by_cases bad : list i ≠ base w.g (.hash (.part ob)) ∨ ¬ dueOut w.g w.s i a sum ∨ isBatch a.proc.t ∧ r.request.1 ≠ []
  · refine steps_some h hl hr (left_bad lv wt bad) fun A _ _ => ⟨.nothing, dropOf (w.B.mended i a'), none, _, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told,
      right_bad lv' wt' h.static.shown (by rwa [due (A.seen.mono (List.subset_cons_self ..)), t₁]), (sh.aged sh.drop).2, ⟨rfl, rfl⟩, acts_pure ..,
      quiet_end (ks := w.s.kinds) A.1 ⟨fun y u => by cases List.mem_singleton.1 u; rfl, nofun⟩ (fun _ _ u => by cases List.mem_singleton.1 u) (fun _ => .inl) h hi rfl
        (dead sh.drop rfl rfl rfl rfl rfl) (.dead fun u => by cases u.1)⟩
  obtain ⟨h₁, h₂, q⟩ : list i = base w.g (.hash (.part ob)) ∧ dueOut w.g w.s i a sum ∧ (isBatch a.proc.t → r.request.1 = []) := by
    simpa only [not_or, not_not, not_and] using bad
  have L := left_on (W := W) (armed := (w.S.desk i).armed) (handed := handed) (tags := tags) lv wt h₁ h₂ q
  obtain ⟨th, eth⟩ : ∃ th, base w.g (.hash (viewAt a r list).raw) = th := ⟨_, rfl⟩
  obtain ⟨new, en⟩ : ∃ new, [heardAt w.g (viewAt a r list), heardAt w.g (partOf a.proc i handed tags sum ob)] = new := ⟨_, rfl⟩
  have tr : True' w.g new [] := en ▸ ⟨fun y u => by
    rcases List.mem_cons.1 u with rfl | u
    exacts [rfl, by cases List.mem_singleton.1 u; rfl], nofun⟩
  have no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new := en ▸ fun c v u => by
    rcases List.mem_cons.1 u with u | u
    · cases u
    · cases List.mem_singleton.1 u
  have rv : (Sum.inl (viewAt a r list), th) ∈ new ++ w.s.seen := by rw [← en, ← eth]; exact .head _
  have rp : (Sum.inl (partOf a.proc i handed tags sum ob), list i) ∈ new ++ w.s.seen := by rw [← en, h₁]; exact .tail _ (.head _)
  have sub : w.s.seen ⊆ new ++ w.s.seen := List.subset_append_right ..
  dsimp only at L
  rw [eth, en] at L
  intro A₀
  have A₁ : Mid.Good { w.s with seen := new ++ w.s.seen } := apart_runs i _ _ (by rw [← L, ← left_snd hl]; exact A₀)
  have A' : Seen.Apart (new ++ w.s.seen) := A₁.1
  have A : w.s.Good := ⟨A'.mono sub, A₁.2⟩
  let H' : Path G := (r, handed, th) :: H
  have q' : isBatch o.t → r.request.1 = [] := fo.1 ▸ q
  have mem' : i ∈ tagging o.t (H.length + 1) := fo.1 ▸ mem
  have V {ks x wd y} := h.wide (i := i) (p := p) (run := run) (x := x) (wd := wd) (y := y) (ks := ks) A' tr
  have at₁ {ks x wd y dB dr} : (w.ext (kinded w.s new ks) (w.S.log.add (.step i run x wd [])) (update w.S.desk i (Both.placed (w.S.desk i) p none y)) dB dr).At i o th H' :=
    At.next V fo at' dp mem' rp rv
  have k₁ : Kind (new ++ w.s.seen) a.proc.first (!isBatch a.proc.t) := by
    rw [show a.proc.first = o.x.th by rw [← fo.2.1]; rfl, fo.1]; exact at'.root.kind.2.mono sub
  have k₂ : Kind (new ++ w.s.seen) th (!isBatch a.proc.t) := fo.1 ▸ (at₁ (ks := []) (x := .inr (.copy 0 0)) (wd := {}) (y := none) (dB := w.B.desk) (dr := [])).kind.2
  have k₀ : ∀ y ∈ w.s.kinds, Kind (new ++ w.s.seen) y.1 y.2 := fun y u => (h.names.kinds y u).mono sub
  have more {ks ks'} (nk : NewKinds a.proc th ks) (k : ∀ y ∈ ks', Kind (new ++ w.s.seen) y.1 y.2) : ∀ y ∈ ks ++ ks', Kind (new ++ w.s.seen) y.1 y.2 := fun y u => by
    rcases List.mem_append.1 u with u | u
    · rcases nk y u with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simpa only [b, Bool.not_true] using k₁
      · simpa only [Bool.not_eq_true _ ▸ b, Bool.not_false] using k₂
    · exact k y u
  have un₁ {ks : List (Dig × Bool)} (k : ∀ y ∈ ks, Kind (new ++ w.s.seen) y.1 y.2) (b : isBatch a.proc.t) : (a.proc.first, !false) ∉ ks := fun u => by
    have := (k _ u).unique A' k₁; rw [b] at this; cases this
  have op : w.Open i o a.proc.th H := (eq_or_ne H []).imp_right fun ne => ⟨gave ne, by
    unfold dueOut at h₂; dsimp only at h₂
    rw [if_neg fun u => ne (List.length_eq_zero_iff.1 (by omega)), dp, h.out, fo.1, fo.2.2] at h₂
    exact h₂.2.1⟩
  have said : w.Spoke a.proc.th i (w.msg o H) := by
    by_cases ne : H = []
    exacts [sp ne, (at'.word sn).1 ▸ (h.voiced A at' ne op).1]
  have own : Owned i a.proc.memory := em ▸ at'.1 ▸ owned_at at'.2.2.1 at'.mem
  obtain ⟨ks₁, nk₁, M⟩ := left_middle (W := W) (g := w.g) (s := { w.s with seen := new ++ w.s.seen }) (r := r) (handed := handed) (tags := tags) (i := i) (em ▸ st.2.2.2.2.1)
    (streams w.g w.K o) th (un₁ k₀) fun b u => by have := (k₀ _ u).unique A' k₂; rw [Bool.eq_false_iff.2 b] at this; cases this
  have I := h.inner (th := th) (r := r) (handed := handed) (tags := tags) A ok.1 fo es sf at' em sn dp op said q' { w.s with seen := new ++ w.s.seen } rfl rfl
  have R := right_good (W := W) (armed := (w.S.desk i).armed) (σ := w.σ) (t₀ := ⟨.keygen 0, []⟩) (n₀ := 0) (handed := handed) (tags := tags) lv' wt' h.static.shown h₁ ((due A.1).2 h₂) (t₁ ▸ q)
  have ev : viewAt (w.B.mended i a') r list = viewAt a r list := by rw [viewAt, dp', t₁, t₂]
  dsimp only at M I R
  rw [ev, eth] at R
  rw [left_then _ M] at L
  generalize Hop.eval (leftAns W w.g i a.ring _ _ _ _) _ = y at I L
  generalize Hop.eval (rightAns w.g w.K w.B i _ _ _) _ = y' at I R
  obtain ⟨kin, sd', ey, sf', alt⟩ := I
  have k₃ := more nk₁ k₀
  have s₀ := sh.2.2.took (th := th) (r := r) sd'
  have stp {b : Seat G} (d : b.proc.memory.batch.isSome) (e₁ : b.proc.t = a.proc.t) (e₂ : b.proc.rid = a.proc.rid) :
      stamp a b = some (a.proc.t, a.proc.rid, a.proc.age) ∧ aged a b = { b with proc.age := a.proc.age + 1 } := by
    have : b.proc.depth ≠ 0 := by simp [Proc.depth, d]
    exact ⟨by rw [stamp, if_neg this, e₁, e₂], by rw [aged, if_neg this]⟩
  by_cases sn' : ∃ b, y.1.1 = .sent b
  swap
  · have ns : ∀ m, y.1.1 ≠ .sent m := fun m u => sn' ⟨m, u⟩
    rw [madeOn_quiet (y := (y.1, y.2.1)) ns] at L
    by_cases rd : ready y.2.1
    swap
    · obtain ⟨e₁, s₂, ns', nz, cs⟩ := ends_kin kin ns sh s₀
      rw [closing_ends (y := retagged W w.g _ i a.ring th y) ns fun _ => rd] at L
      replace L : _ = (some ((endsAt a (took' a.proc th r y.2.1) y.1.1).1, (endsAt a (took' a.proc th r y.2.1) y.1.1).2, none), _) := L
      rw [closing_ends (y := ((y'.1.1, 0), y'.2)) ns' fun _ => by rw [s₀.public.2.2.1]; exact rd] at R
      refine steps_some h hl hr L (fun _ _ _ => ?_) A₀
      refine ⟨_, _, none, _, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, R.trans (rights_pure ..), (sh.aged s₂).2, ⟨rfl, rfl⟩,
        by rw [e₁, truly_plain nz]; exact acts_pure .., ?_⟩
      generalize (endsAt a (took' a.proc th r y.2.1) y.1.1).1 = wd
      rcases cs with cs | cs <;> rw [cs] at s₂ ⊢ <;>
        exact quiet_end A' tr no (fun y u => .inr (k₃ y u)) h hi rfl (dead s₂ rfl rfl rfl rfl rfl) (.dead fun u => by cases u.1)
    obtain ⟨e₁, e₂, -, ts⟩ := alt.resolve_left fun u => u.2 rd
    have rd' : ready (w.A o H').2 := e₂ ▸ rd
    have kb' : isBatch o.t := ready_batch rd'
    have kb : isBatch a.proc.t := fo.1 ▸ kb'
    obtain ⟨-, -, -, qt, -, -, c, pl, _, _, _, ec, res, -⟩ := ready_stage at'.2.2.1 at'.mem sn rd'
    replace res : c.result.join = some pl := by rw [res]; rfl
    obtain ⟨y₁, μ, y₂⟩ := y
    dsimp only at e₁ e₂ kin sd' s₀ L ns
    subst e₂
    obtain ⟨c', ec', lk⟩ : ∃ c', y'.2.1.phases 0 = some c' ∧ Like c c' := by
      rcases sd'.phases 0 with ⟨u, -⟩ | ⟨_, c', u, u', l⟩
      · cases ec.symm.trans u
      · cases ec.symm.trans u; exact ⟨_, u', l⟩
    have qt' : y'.1.1 = .quiet := by
      rcases kin with ⟨u, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, _, _, u, -⟩
      exacts [u ▸ e₁.trans qt, (ns _ u).elim, by cases (e₁.trans qt).symm.trans u]
    let q₀ := took' a.proc th r (w.A o H').2
    have er : a.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
    have bs : (w.A o H').2.batch.isSome := Owned.batched (owned_at at'.2.2.1 at'.mem) (by rw [ec]; rfl)
    have d₁ : q₀.depth = H.length + 2 := by simp [q₀, Proc.depth, took', bs, ps]
    have C := left_deposit (W := W) (g := w.g) (i := i) (a := a) (p := q₀) (y := retagged W w.g w.K i a.ring th (y₁, (w.A o H').2, y₂))
      (s := { w.s with seen := new ++ w.s.seen, kinds := ks₁ ++ w.s.kinds, made := [] ++ w.s.made }) kb (e₁.trans qt) (c := c) (pl := pl)
      (by show pool (w.A o H').2 = _; simp [pool, show (w.A o H').2.phases 0 = _ from ec, res])
    rw [right_deposit (y := ((y'.1.1, 0), y'.2)) (t₁ ▸ kb) qt' (c := c') (pl := pl) (by show pool y'.2.1 = _; simp [pool, ec', lk.result, res])] at R
    dsimp only at C
    rw [d₁, show q₀.t = o.t from fo.1, show q₀.th = th from rfl, show q₀.rid = o.x.rid from er] at C
    generalize ed : does w.g true true true true i (.old a.ring (.deposit o.x.rid _ _)) _ = d at C
    generalize ez : does w.g true true true true i (.old a.ring (.close .view th _ _ _)) _ = z at C
    rw [fo.2.2] at ed ez
    let dep := heardAt w.g (.deposit o.x.rid (slotted pl.maskedKey))
    have A₂ : Seen.Apart (dep :: new ++ w.s.seen) := by
      have := A₀
      rw [left_snd hl, L.trans C] at this
      have e : z.2.seen = dep :: new ++ w.s.seen := by rw [← ez, close_seen, ← ed, deposit_seen]; rfl
      exact e ▸ this.1
    have E := Inv.deposit_end (run := run) (new := dep :: new) (ks := ks₁ ++ w.s.kinds) (x₀ := .inr (.give p (.layer (.reply r handed tags sum list ob)))) hG sd h hi hl ok lv wt A A₂
      ⟨fun y u => (List.mem_cons.1 u).elim (fun e => e ▸ rfl) (tr.1 y), nofun⟩ (fun c v u => (List.mem_cons.1 u).elim (fun e => nomatch (congrArg (·.1) e : Sum.inr _ = Sum.inl _)) (no c v))
      (fun y u => .inr ((k₃ y u).mono (List.subset_cons_self ..))) at' (.tail _ rp) (.tail _ rv) q' op ts rfl kb' rd' sd' ec res ec' rfl (.head _) ed ez
    refine steps_shell h hl hr (L.trans C) (fun _ bu _ => ?_) A₀
    have s₁ (x) := (stp (b := { a with proc := OnBytes.Core.termed q₀ c x }) bs rfl rfl).1
    have s₂ (x x') : Shadow { a with proc := OnBytes.Core.termed q₀ c x }
        { w.B.mended i a' with proc := OnBytes.Core.termed (took' (w.B.mended i a').proc th r y'.2.1) c' x' } := ⟨sh.1, sh.2.1, s₀.termed lk⟩
    rw [spoke', s₁] at bu ⊢
    obtain ⟨B, σ, T, I⟩ := E bu
    refine ⟨.sealed ([], [], []), _, none, B, σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened, w.fedY, w.told, R,
      (sh.aged (s₂ (termOn i c pl 0) _)).2.trans (s₁ _), ⟨rfl, rfl⟩, fun k l => ?_, I⟩
    refine (acts_then (a := ⟨⟩) _ ?_).trans (T k l)
    exact acts_pure ..
  obtain ⟨b, eb⟩ := sn'
  obtain ⟨e₁, e₂, e₃, ts⟩ := alt.resolve_left fun u => u.1 b eb
  obtain ⟨y₁, μ, y₂⟩ := y
  dsimp only [retagged] at eb e₁ e₂ e₃ kin sd' ey s₀ L
  subst e₂ e₃
  obtain ⟨b', eb'⟩ : ∃ b', y'.1.1 = .sent b' := by
    rcases kin with ⟨-, u | ⟨_, u⟩⟩ | ⟨_, b', -, u⟩ | ⟨_, _, _, _, u, -⟩
    all_goals first | exact ⟨_, u⟩ | cases eb.symm.trans u
  rw [right_sent (y := ((y'.1.1, 0), y'.2)) eb'] at R
  have eb₁ : (w.A o H').1.1 = .sent b := e₁ ▸ eb
  have sn₁ : w.Sent o H' := ⟨b, eb₁⟩
  have st₁ := Core.Sent.stage at'.2.2.1 at'.mem sn₁
  have bs : (w.A o H').2.batch.isSome := st₁.2.2.2.2.1
  let q₀ := took' a.proc th r (w.A o H').2
  let mk := madeOn W i a.ring th 0 (y₁, (w.A o H').2)
  obtain ⟨ks₂, u, nk₂, hu, C⟩ := left_sent (W := W) (g := w.g) (i := i) (a := a) (p := q₀) (y := ((retag W w.g w.K i a.ring th 0 (y₁, (w.A o H').2)).1, (w.A o H').2, w.wrote o H'))
    (s := { w.s with seen := new ++ w.s.seen, kinds := ks₁ ++ w.s.kinds, made := mk ++ w.s.made }) eb (un₁ k₃)
  have k₄ := more nk₂ k₃
  have d₁ : q₀.depth = H.length + 2 := by simp [q₀, Proc.depth, took', bs, ps]
  have ag₀ : w.s.Agrees .view th (tagging o.t (H.length + 2)) i o.ring := by
    obtain ⟨V₀, h₀⟩ := h.grow_hashed (i := i) (p := p) (run := run) (x := .inr (.copy 0 0)) (y := {}) A' tr no rfl
    exact (h₀.agrees hG A' (At.next V₀ fo at' dp mem' rp rv)).1 (tags_next at' (fun kb l => at'.1 ▸ st₁.2.2.2.2.2.2.2.2.2.2.2.1 kb (by rw [lock, if_pos kb]; exact l)) (fo.1 ▸ old.1))
  dsimp only at C
  rw [bytes_eq fo at' ps rfl eb₁ (fun kb => fo.2.1 ▸ hu (fo.1 ▸ kb)) (show (retag W w.g w.K i a.ring th 0 (y₁, (w.A o H').2)).1.2 = _ by simp only [retag, eb, fo.2.2]; rfl), d₁, show q₀.t = o.t from fo.1, show q₀.th = th from rfl, does_close,
    if_neg fun c => c.2 (by rw [fo.2.2]; exact ag₀)] at C
  have hm (x) : x ∈ mk ↔ i ∈ echoOf (w.A o H').2 ∧ ∃ k, x = (o.ring k, i, k, th, W.said (faceOf (w.A o H').2 0) i ((w.msg o H').entry k)) := by
    rw [mem_madeOn (c := b) eb, st₁.2.2.2.2.2.2.2.2.1, fo.2.2, show w.msg o H' = b from congrArg bodyOf eb₁]
  obtain ⟨s₁, s₃⟩ := stp (b := goneOn i a q₀) bs rfl rfl
  have s₂ := sh.gone (i := i) s₀
  let c' := goneOn i (w.B.mended i a') (took' (w.B.mended i a').proc th r y'.2.1)
  obtain ⟨stored, σ₁, sto, T₁, h₁⟩ : ∃ stored σ₁, ((w.wrote o H').isSome → o.x.rid ∈ stored) ∧
      (∀ k l, acts w.g (((w.wrote o H').map (·.1)).elim (pure ()) (storing (aged (w.B.mended i a') c').proc)) (shell w.B k l) w.σ =
        .pure ((⟨⟩, shell { w.B with stored := stored } k l), σ₁)) ∧
      Both.Inv { w with B := { w.B with stored := stored }, d := σ₁.1, z := σ₁.2.1, u := σ₁.2.2.1, used := σ₁.2.2.2 } m := by
    rcases wr : w.wrote o H' with _ | yk
    · exact ⟨w.B.stored, w.σ, nofun, fun _ _ => acts_pure .., h⟩
    have len := (st₁.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [show Core.wrote w.g w.K o _ = _ from wr]; rfl)).2
    have ne : H ≠ [] := fun c => by subst c; revert len; cases o.t <;> simp [writeK, H']
    obtain ⟨stored, σ₁, u₁, u₂, u₃⟩ := h.storing (e := (r, handed, th)) hG sd A ⟨at', ne, sn, op, ts⟩ wr
    exact ⟨stored, σ₁, fun _ => u₁, fun k l => u₂ k l _ (t₃.trans (by rw [← fo.2.1]; rfl)) rfl (t₁.trans fo.1) (s₂.public.1.trans d₁), u₃⟩
  let w₁ : Both W := { w with B := { w.B with stored := stored }, d := σ₁.1, z := σ₁.2.1, u := σ₁.2.2.1, used := σ₁.2.2.2 }
  obtain ⟨u₁, -⟩ | ⟨_, _, u₁, u₂, ok₁⟩ := h₁.procs i hi p
  · cases hl.symm.trans u₁
  cases hl.symm.trans u₁
  cases hr.symm.trans u₂
  have E := Inv.sent_end (w := w₁) (run := run) (ks := ks₂ ++ (ks₁ ++ w.s.kinds)) (x₀ := .inr (.give p (.layer (.reply r handed tags sum list ob)))) hG sd h₁ hi hl ok₁ lv wt A A' tr no
    (fun y u => .inr (k₄ y u)) at' rp rv q' op ts rfl sn₁ sd' sf' ey sto hm
  refine steps_shell h hl hr (L.trans C) (fun _ bu _ => ?_) A₀
  rw [spoke', s₁, fo.2.2] at bu ⊢
  dsimp only at E
  rw [fo.2.2] at E
  obtain ⟨B, σ, T, I⟩ := E bu
  refine ⟨.sealed ([], [], []), c', y'.2.2.map (recordOf (w.B.mended i a').ring), B, σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened, w.fedY, w.told, R, (sh.aged s₂).2.trans s₁,
    ⟨by rw [Option.map_map, Option.map_map]; exact ey, by
      rcases u : y'.2.2 with _ | x <;> rcases v : w.wrote o H' with _ | z <;> rw [u, v] at ey <;>
        first | rfl | exact Prod.ext rfl (congrArg₂ (listing · · i) (congrArg Proc.t s₂.2.2.1 :) (congrArg Prod.snd s₂.2.1 :) :) | cases ey⟩, fun k l => ?_, I⟩
  refine (acts_then (a := ⟨⟩) _ ?_).trans (T k l)
  rw [Option.map_map]; exact T₁ k l
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
