import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreReplyB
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
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (took' lastIn partOf echoIn)
open Both

theorem take_idle {b : Seat G} (n : ¬ (b.proc.live ∧ b.proc.waits)) (armed r handed tags sum list ob) :
    b.take W i armed (.layer (.reply r handed tags sum list ob)) = pure none := by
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
  have em : msgAt W w.g w.K o H' = b := congrArg bodyOf eb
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
  rw [em, xi, ← sd, ← e]
  exact bt a.proc.t (r :: a.proc.past) fo.1 (by rw [eH, ps]; rfl) _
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
    rw [take_idle (by rw [(sm.task (i := i)).2.2.2.2.1, sm.public.2.1]; exact n), h.static.chest]
    exact mocks_pure ..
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
  have ft := h.static.fits
  have us₀ : Uses w.s.toChest i a.ring := fo.2.2 ▸ at'.uses
  have us : Uses w.B.chest i (w.B.mended i a').ring := by rw [sh.1, fo.2.2]; exact h.static.uses at'.uses
  have dead {b b' : Seat G} {new ks as ev} (s : Shadow b b') (d : b.proc.live = false) (e₁ : b.proc.t = a.proc.t) (e₂ : b.proc.source = a.proc.source)
      (e₃ : b.proc.nonce = a.proc.nonce) (e₄ : b.sent = a.sent) (e₅ : b.proc.parts = a.proc.parts := by rfl) :
      (w.grown i p (kinded w.s new ks as) ev).ProcOk i (aged a b) (aged (w.B.mended i a') b') :=
    ⟨(sh.aged s).1, by show b.proc.t.Ok; rw [e₁]; exact ok.2.1, by show i ∈ everyone b.proc.t; rw [e₁]; exact ok.2.2.1, by
      show (Sum.inr (.inl (i, b.proc.source)), b.proc.nonce) ∈ new ++ w.s.seen; rw [e₂, e₃]; exact List.mem_append_right _ ok.2.2.2.1, by
      show ∀ j ∈ mates i b.proc.t, ((i, b.proc.source, ⟨bare b.proc.t, b.proc.parts⟩, j), b.sent j) ∈ w.s.sends; rw [e₁, e₂, e₄, e₅]; exact ok.2.2.2.2.1,
      fun u => by cases d.symm.trans u⟩
  have due (A : w.s.seen.Apart) : dueIn w.g w.K w.B i (w.B.mended i a') sum ↔ dueOut w.g w.K w.s i a sum := by
    unfold dueIn dueOut; dsimp only; rw [dp', t₁, t₂, sh.1]; split_ifs with c
    · rfl
    obtain ⟨o', H', a₁, -, -, -, -, -, fm⟩ := h.gave_at A at' hi (gave fun u => c (by rw [dp, u]; rfl))
    obtain ⟨rfl, -⟩ := At.same A h.static.seen at' a₁
    rw [h.out, dp, fo.1, fo.2.2]; exact (and_iff_right fm).symm
  have ep : partOf (w.B.mended i a').proc i handed tags sum ob = partOf a.proc i handed tags sum ob := by rw [partOf, t₂]
  by_cases bad : list i ≠ base w.g (.hash (.part ob)) ∨ ¬ dueOut w.g w.K w.s i a sum ∨ isBatch a.proc.t ∧ r.request.1 ≠ []
  · refine steps_some h hl hr (left_bad lv wt ft us₀ bad) fun A _ _ _ _ => ⟨.nothing, dropOf (w.B.mended i a'), none, _, w.d, w.z, w.u, w.used, w.fedX, w.opened,
      by rw [right_bad lv' wt' h.static.shown us (by rwa [due (A.seen.mono (List.subset_cons_self ..)), t₁]), h.static.chest, ep], (sh.aged sh.drop).2, ⟨rfl, rfl⟩, acts_pure ..,
      quiet_end (ks := w.s.kinds) (as := []) A.1 ⟨fun y u => by cases List.mem_singleton.1 u; rfl, nofun⟩ (fun _ _ u => by cases List.mem_singleton.1 u) (fun _ => .inl) h hi rfl
        (dead sh.drop rfl rfl rfl rfl rfl) fun _ _ _ _ _ _ _ _ _ _ u => by cases u⟩
  obtain ⟨h₁, h₂, q⟩ : list i = base w.g (.hash (.part ob)) ∧ dueOut w.g w.K w.s i a sum ∧ (isBatch a.proc.t → r.request.1 = []) := by
    simpa only [not_or, not_not, not_and] using bad
  have L := left_on (W := W) (armed := (w.S.desk i).armed) (handed := handed) (tags := tags) lv wt ft us₀ h₁ h₂ q
  obtain ⟨th, eth⟩ : ∃ th, base w.g (.hash (viewAt a r list).raw) = th := ⟨_, rfl⟩
  obtain ⟨new, en⟩ : ∃ new, [heardAt w.g (viewAt a r list), heardAt w.g (partOf a.proc i handed tags sum ob)] = new := ⟨_, rfl⟩
  have tr : True' w.g new [] := en ▸ ⟨fun y u => by
    rcases List.mem_cons.1 u with rfl | u
    exacts [rfl, by cases List.mem_singleton.1 u; rfl], nofun⟩
  have no : ∀ c v, (.inr (.inl c), v) ∉ new := en ▸ fun c v u => by
    rcases List.mem_cons.1 u with u | u
    · cases u
    · cases List.mem_singleton.1 u
  have rv : (Sum.inl (viewAt a r list), th) ∈ new ++ w.s.seen := by rw [← en, ← eth]; exact .head _
  have rp : (Sum.inl (partOf a.proc i handed tags sum ob), list i) ∈ new ++ w.s.seen := by rw [← en, h₁]; exact .tail _ (.head _)
  have sub : w.s.seen ⊆ new ++ w.s.seen := List.subset_append_right ..
  dsimp only at L
  rw [eth, en] at L
  intro A₀ cl₀
  have A₁ : Mid.Good { w.s with seen := new ++ w.s.seen } := apart_runs i _ _ (by rw [← L, ← left_snd hl]; exact A₀)
  have cl : w.s.Clean := clean_runs i _ _ (by rw [← left_snd hl]; exact cl₀)
  have A' : Seen.Apart (new ++ w.s.seen) := A₁.1
  have A : w.s.Good := ⟨A'.mono sub, A₁.2⟩
  have ft₁ : Fits W w.g { w.s with seen := new ++ w.s.seen } w.K := ft.hashed h.names.roles A'
  let H' : Path G := (r, handed, th) :: H
  have q' : isBatch o.t → r.request.1 = [] := fo.1 ▸ q
  have mem' : i ∈ tagging o.t (H.length + 1) := fo.1 ▸ mem
  have V {ks as x wd y} := h.wide (i := i) (p := p) (run := run) (x := x) (wd := wd) (y := y) (ks := ks) (as := as) A' tr no
  have at₁ {ks as x wd y dB} : (w.ext (kinded w.s new ks as) (w.S.log.add (.step i run x wd [])) (update w.S.desk i (Both.placed (w.S.desk i) p none y)) dB).At i o th H' :=
    At.next V fo at' dp mem' rp rv
  have k₁ : Kind (new ++ w.s.seen) a.proc.first (!isBatch a.proc.t) := by
    rw [show a.proc.first = o.x.th by rw [← fo.2.1]; rfl, fo.1]; exact at'.root.kind.2.mono sub
  have k₂ : Kind (new ++ w.s.seen) th (!isBatch a.proc.t) := fo.1 ▸ (at₁ (ks := []) (as := []) (x := .inr (.copy 0 0)) (wd := {}) (y := none) (dB := w.B.desk)).kind.2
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
    exacts [sp ne, (h.spoken A at' ne op).1]
  have own : Owned i a.proc.memory := em ▸ at'.1 ▸ owned_at at'.2.2.1 at'.mem
  obtain ⟨ks₁, nk₁, M⟩ := left_middle (W := W) (g := w.g) (s := { w.s with seen := new ++ w.s.seen }) (r := r) (handed := handed) (tags := tags) (K := w.K) (i := i)
    ft₁ us₀ (em ▸ st.2.2.2.2.1)
    (streams w.g w.K o) th (un₁ k₀) fun b u => by have := (k₀ _ u).unique A' k₂; rw [Bool.eq_false_iff.2 b] at this; cases this
  have I := h.inner (th := th) (r := r) (handed := handed) (tags := tags) A ok.1 fo es sf at' em sn dp op said q' { w.s with seen := new ++ w.s.seen } rfl
  have R := right_good (W := W) (armed := (w.S.desk i).armed) (σ := w.σ) (c := w.B.chest) (handed := handed) (tags := tags) lv' wt' h.static.shown us (by
    rcases sh.2.2.2.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · have : a.proc.memory.batch.isSome := em ▸ st.2.2.2.2.1
      rw [e] at this; cases this
    · rw [e]; rfl) h₁ ((due A.1).2 h₂) (t₁ ▸ q)
  have ev : viewAt (w.B.mended i a') r list = viewAt a r list := by rw [viewAt, dp', t₁, t₂]
  dsimp only at M I R
  have ea : askedBy i (w.B.mended i a').proc th = askedBy i a.proc th := by
    rw [askedBy, askedBy, t₁, sh.public.2.2.2.1, show (w.B.mended i a').proc.source = a.proc.source from congrArg Sown.s t₆]
  rw [ev, ep, eth, en, ea, h.static.chest] at R
  rw [left_then _ M] at L
  generalize Hop.eval (leftAns W w.g w.K i a.ring _ _ _ _) _ = y at I L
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
    rw [left_ends (y := retagged W w.g _ i a.ring th y) ns, madeOn_quiet (y := (y.1, y.2.1)) ns] at L
    replace L : _ = (some ((endsAt a (took' a.proc th r y.2.1) y.1.1).1, (endsAt a (took' a.proc th r y.2.1) y.1.1).2, none), _) := L
    refine steps_some h hl hr L (fun _ _ _ _ _ => ?_) A₀ cl₀
    obtain ⟨e₁, s₂, ns', nz, cs⟩ := ends_kin kin ns sh s₀
    refine ⟨(endsAt (w.B.mended i a') (took' (w.B.mended i a').proc th r y'.2.1) y'.1.1).1, (endsAt (w.B.mended i a') (took' (w.B.mended i a').proc th r y'.2.1) y'.1.1).2,
      none, _, w.d, w.z, w.u, w.used, w.fedX, w.opened, ?_, (sh.aged s₂).2, ⟨rfl, rfl⟩, by rw [e₁, truly_plain nz]; exact acts_pure .., ?_⟩
    · rw [h.static.chest]; refine R.trans ?_
      generalize y'.1.1 = v at ns' ⊢
      cases v <;> first | rfl | exact (ns' _ rfl).elim
    generalize (endsAt a (took' a.proc th r y.2.1) y.1.1).1 = wd
    rcases cs with cs | cs | ⟨cs, kb, rd⟩
    · rw [cs] at s₂ ⊢
      exact quiet_end A' tr no (fun y u => .inr (k₃ y u)) h hi rfl (dead s₂ rfl rfl rfl rfl rfl) fun _ _ _ _ _ _ _ _ _ _ u => by cases u
    · rw [cs] at s₂ ⊢
      exact quiet_end A' tr no (fun y u => .inr (k₃ y u)) h hi rfl (dead s₂ rfl rfl rfl rfl rfl) fun _ _ _ _ _ _ _ _ _ _ u => by cases u
    rw [cs] at s₂ ⊢
    obtain ⟨-, e₂, -, ts⟩ := alt.resolve_left fun u => u.2 rd
    have kb' : isBatch o.t := fo.1 ▸ kb
    have rd' : ready (w.A o H').2 := e₂ ▸ rd
    have rs := OnBytes.Core.ready_stage (e := (r, handed)) (at'.admits kb') ((sent_batch kb').1 sn) (by rw [Both.A, run_batch kb'] at rd'; exact rd')
    rw [show batchAt (formOf W) (seenBy w.g w.K o.x.i o.ring) noKeys o.recs o.t o.x ((r, handed) :: flat H) = w.A o H' from (run_batch (H := H') kb').symm, flat_length] at rs
    obtain ⟨ln, -, -, -, np, c, _, _, _, _, ec, -⟩ := rs
    have bs : y.2.1.batch.isSome := Option.isSome_iff_ne_none.2 fun u => by
      cases ec.symm.trans ((owned_at at'.2.2.1 at'.mem).2.2 (e₂ ▸ u) 0)
    obtain ⟨s₁, s₃⟩ := stp (b := { a with proc := took' a.proc th r y.2.1 }) bs rfl rfl
    obtain ⟨ag', lin⟩ := h.stepped (y' := none) hl ok lv wt (V (ks := ks₁ ++ w.s.kinds) (as := askedBy i a.proc th) (x := .inr (.give p (.layer (.reply r handed tags sum list ob))))
      (wd := ⟨wd, [], some (a.proc.t, a.proc.rid, a.proc.age), none, [], none⟩) (y := none))
    refine quiet_end A' tr no (fun y u => .inr (k₃ y u)) h hi rfl ⟨(sh.aged s₂).1, ok.2.1, ok.2.2.1, sub ok.2.2.2.1, ok.2.2.2.2.1, fun _ => .inr ⟨o, H', ?_⟩⟩ ?_
    · rw [spoke', s₁, s₃]
      refine ⟨fo, es, fun n => (n kb').elim, at₁, Passed.next (w := w) at' mem' q' sn op ts, kn, congrArg (r :: ·) ps, ag', .inr ⟨kb, ?_, rd', congrArg (·.batch) e₂, c, fun _ => False, ec,
        by rw [OnBytes.Core.spend_none]; exact e₂ ▸ ec, fun k => .inl (e₂ ▸ np k)⟩⟩
      have := st.2.2.2.2.2.2.2.2.2.2.2.1 kb' (by rw [lock, if_pos kb']; omega)
      rwa [at'.1, ← fo.1] at this
    · rw [spoke', s₁, s₃]
      intro v₀ o' th' H₁ c' ts msg bg s l _ _ er lt
      have := (lin (show (ages _ i a.proc.rid).Nodup by rw [show ∀ L : Log (layered W), ages L i a.proc.rid = ages L i o'.x.rid from fun _ => congrArg _ er]; exact l)).1 v₀ o' th' H₁ ts msg bg.1 bg.2.2.2.2.2.2.2 s er.symm
      exact (Nat.not_lt.2 this lt).elim
  obtain ⟨b, eb⟩ := sn'
  obtain ⟨e₁, e₂, e₃, ts⟩ := alt.resolve_left fun u => u.1 b eb
  obtain ⟨y₁, μ, y₂⟩ := y
  dsimp only [retagged] at eb e₁ e₂ e₃ kin sd' ey s₀ L
  subst e₂ e₃
  obtain ⟨b', eb'⟩ : ∃ b', y'.1.1 = .sent b' := by
    rcases kin with ⟨-, u | ⟨_, u⟩⟩ | ⟨_, b', -, u⟩ | ⟨_, _, _, _, u, -⟩
    all_goals first | exact ⟨_, u⟩ | cases eb.symm.trans u
  rw [eb'] at R
  have eb₁ : (w.A o H').1.1 = .sent b := e₁ ▸ eb
  have sn₁ : w.Sent o H' := ⟨b, eb₁⟩
  have st₁ := Core.Sent.stage at'.2.2.1 at'.mem sn₁
  have bs : (w.A o H').2.batch.isSome := st₁.2.2.2.2.1
  let q₀ := took' a.proc th r (w.A o H').2
  let mk := madeOn W i a.ring th 0 (y₁, (w.A o H').2)
  obtain ⟨ks₂, u, nk₂, hu, C⟩ := left_sent (W := W) (g := w.g) (i := i) (a := a) (p := q₀) (y := ((retag W w.g w.K i a.ring th 0 (y₁, (w.A o H').2)).1, (w.A o H').2, w.wrote o H'))
    (s := { w.s with seen := new ++ w.s.seen, kinds := ks₁ ++ w.s.kinds, asked := askedBy i a.proc th ++ w.s.asked, made := mk ++ w.s.made }) eb (un₁ k₃)
  have k₄ := more nk₂ k₃
  have d₁ : q₀.depth = H.length + 2 := by simp [q₀, Proc.depth, took', bs, ps]
  have ag₀ : w.s.Agrees .view th (tagging o.t (H.length + 2)) i o.ring := by
    obtain ⟨V₀, h₀⟩ := h.grow_hashed (i := i) (p := p) (run := run) (x := .inr (.copy 0 0)) (y := {}) A' tr no rfl
    exact (h₀.agrees hG A' (At.next V₀ fo at' dp mem' rp rv)).1 (tags_next at' sn₁ (fo.1 ▸ old))
  dsimp only at C
  rw [bytes_eq fo at' ps rfl eb₁ (fun kb => fo.2.1 ▸ hu (fo.1 ▸ kb)) (show (retag W w.g w.K i a.ring th 0 (y₁, (w.A o H').2)).1.2 = _ by simp only [retag, eb, fo.2.2]; rfl), d₁, show q₀.t = o.t from fo.1, show q₀.th = th from rfl, does_close,
    if_neg fun c => c.2 (by rw [fo.2.2]; exact ag₀)] at C
  have hm (x) : x ∈ mk ↔ i ∈ echoOf (w.A o H').2 ∧ ∃ k, x = (o.ring k, i, k, th, W.said (faceOf (w.A o H').2 0) i ((w.msg o H').entry k)) := by
    rw [mem_madeOn (c := b) eb, st₁.2.2.2.2.2.2.2.2.1, fo.2.2, show w.msg o H' = b from congrArg bodyOf eb₁]
  obtain ⟨s₁, s₃⟩ := stp (b := goneOn i a q₀) bs rfl rfl
  have s₂ := sh.gone (i := i) s₀
  let c' := goneOn i (w.B.mended i a') (took' (w.B.mended i a').proc th r y'.2.1)
  obtain ⟨stored, σ₁, sto, T₁, h₁⟩ : ∃ stored σ₁, ((w.wrote o H').isSome → o.x.rid ∈ stored) ∧
      (∀ ch k l, acts w.g (((w.wrote o H').map (·.1)).elim (pure ()) (storing (aged (w.B.mended i a') c').proc)) (shell { w.B with chest := ch } k l) w.σ =
        .pure ((⟨⟩, shell { w.B with stored := stored, chest := ch } k l), σ₁)) ∧
      Both.Inv { w with B := { w.B with stored := stored }, d := σ₁.1, z := σ₁.2.1, u := σ₁.2.2.1, used := σ₁.2.2.2 } m := by
    rcases wr : w.wrote o H' with _ | yk
    · exact ⟨w.B.stored, w.σ, nofun, fun _ _ _ => acts_pure .., h⟩
    have len := (st₁.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [show Core.wrote w.g w.K o _ = _ from wr]; rfl)).2
    have ne : H ≠ [] := fun c => by subst c; revert len; cases o.t <;> simp [writeK, H']
    obtain ⟨stored, σ₁, u₁, u₂, u₃⟩ := h.storing (e := (r, handed, th)) hG sd A ⟨at', ne, sn, op, ts⟩ wr
    exact ⟨stored, σ₁, fun _ => u₁, fun ch k l => u₂ ch k l _ (t₃.trans (by rw [← fo.2.1]; rfl)) rfl, u₃⟩
  let w₁ : Both W := { w with B := { w.B with stored := stored }, d := σ₁.1, z := σ₁.2.1, u := σ₁.2.2.1, used := σ₁.2.2.2 }
  obtain ⟨u₁, -⟩ | ⟨_, _, u₁, u₂, ok₁⟩ := h₁.procs i hi p
  · cases hl.symm.trans u₁
  cases hl.symm.trans u₁
  cases hr.symm.trans u₂
  have E := Inv.sent_end (w := w₁) (run := run) (ks := ks₂ ++ (ks₁ ++ w.s.kinds)) (as := askedBy i a.proc th) (x₀ := .inr (.give p (.layer (.reply r handed tags sum list ob)))) hG sd h₁ hi hl ok₁ lv wt A cl A' tr no
    (fun y u => .inr (k₄ y u)) at' rp rv q' op ts rfl sn₁ sd' sf' ey sto hm
  refine steps_shell h hl hr (L.trans C) (fun _ _ _ bu _ => ?_) A₀ cl₀
  rw [spoke', s₁, fo.2.2] at bu ⊢
  dsimp only at E
  rw [fo.2.2] at E
  obtain ⟨B, σ, T, I⟩ := E bu
  refine ⟨.sealed ([], [], []), c', y'.2.2.map (recordOf (w.B.mended i a').ring), B, σ.1, σ.2.1, σ.2.2.1, σ.2.2.2, w.fedX, w.opened, by rw [closed_chest, h.static.chest]; exact R, (sh.aged s₂).2.trans s₁,
    ⟨by rw [Option.map_map, Option.map_map]; exact ey, by
      rcases u : y'.2.2 with _ | x <;> rcases v : w.wrote o H' with _ | z <;> rw [u, v] at ey <;> first | rfl | cases ey⟩, fun k l => ?_, I⟩
  rw [closed_chest]
  refine (acts_then (a := ⟨⟩) _ (by rw [Option.map_map]; exact T₁ _ k l)).trans ((acts_then _ (acts_get ..)).trans ?_)
  have pa := h.path A.1 at' gave
  rw [← t₂] at pa
  exact (congrArg (fun x => acts w.g (Moves.sealing i ⟨_, handed, _, (r, handed, th) :: x⟩) _ _) pa).trans (T k l)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
