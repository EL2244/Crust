import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSignB
import MoulinHelped.Sealed.OnBytes.Proof.CoreSign
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded lookup_at lookup_ne phase_nil phase_form commons_length)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
open MoulinHelped.Sealed.OnBytes.Core (madeBy echoIn shade_step sign_true face_echo)

/-- The shares that the steps of a batch read at a seat. -/
abbrev sharesAt (i : Party G) (c : Seat G) : Shares G := (keyIn c.proc.t).toList.map (i, ·, c.share)
theorem take_sign (c : Seat G) (b : isBatch c.proc.t) (armed k r) : c.take i W armed (.layer (.sign k r)) =
    Option.map (fun y => (y.1, { c with proc := y.2 }, none)) <$> old c.ring (c.proc.take i (formOf W) (sharesAt i c) armed (.sign k r)) :=
  if_pos (isBatch_iff.symm.trans b)
theorem rights_sign (h : w.Inv m) (a : Proc G) (κ l k t n) {r : Request (types G Unit)} {ts} (aux : r.aux = .attempts ts) (σ) :
    let v := base w.g (.hash (Hashed.opening (G := G) a.th false ts r.msg).raw)
    let y := Hop.eval (rightAns w.g w.K w.B i κ v (faceOf a.memory (k + 1))) (Sessions.step (formOf W).level i l 0 a.memory (k + 1) (.inl (.sign r)))
    rights w.g ((old κ (a.sign i (formOf W) l k r)).via (w.B.mock i t n)) σ =
      .pure (if y.1.1 matches .sent _ then some (spoken (y.1.1, 0), { a with memory := y.2, phase := update a.phase k (v, v) }) else none, σ) := by
  intro v y
  simp only [Proc.sign, aux, old_bind, Common.via_bind]
  exact (rights_then _ (rights_then (f := pure) (rights_cell ..) |>.trans (rights_pure ..))).trans
    ((rights_then _ (rights_inner h.static.shown a t n l 0 v v (k + 1) _ σ)).trans (rights_pure ..))
theorem lefts_sign {g : Fix G} (a : Proc G) (sb : a.memory.batch.isSome) (κ l k) {r : Request (types G Unit)} {ts} (aux : r.aux = .attempts ts) (s : Mid G) :
    let v := base g (.hash (Hashed.opening (G := G) a.th false ts r.msg).raw)
    let y := Hop.eval (leftAns W g i κ 0 v (faceOf a.memory (k + 1)) s) (Sessions.step (formOf W).level i l 0 a.memory (k + 1) (.inl (.sign r)))
    lefts g i (old κ (a.sign i (formOf W) l k r)) s = (if y.1.1 matches .sent _ then some (spoken (retag W g s.keys i κ v (k + 1) y).1, { a with memory := y.2, phase := update a.phase k (v, v) }) else none,
      { s with seen := [(.inl (.opening a.th false ts r.msg), v)] ++ s.seen, made := madeOn W i κ v (k + 1) y ++ s.made }) := by
  intro v y
  simp only [Proc.sign, aux, lefts, old_bind, runs_bind]
  rw [show runs g true true true true i (old κ (want (.hash (.opening a.th false ts r.msg)))) s = _ from runs_wish .., does_hash]
  have := lefts_inner (W := W) (g := g) (κ := κ) (i := i) a 0 l 0 v v (k + 1) (.inl (.sign r)) sb { s with seen := (.inl (.opening a.th false ts r.msg), v) :: s.seen }
  simp only [lefts] at this
  erw [this]; rfl

/-- An online phase opens. -/
theorem step_sign (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k r) : w.Steps i run (.inr (.give p (.layer (.sign k r)))) m := by
  have shut (no : ∀ a a', (w.S.desk i).procs p = some a → w.ProcOk i a a' →
      ¬ (isBatch a.proc.t ∧ a.proc.live ∧ ready a.proc.memory ∧ (i ∈ a.proc.t.signers → r ∈ (w.S.desk i).armed) ∧ ∃ ts, r.aux = .attempts ts)) :
      w.Steps i run (.inr (.give p (.layer (.sign k r)))) m := by
    refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    all_goals
      have sh := ok.1.mended (i := i) w.B
      have n := no a a' hl ok
      have none' (b : Seat G) (e₀ : b.proc.t = a.proc.t) (e₁ : b.proc.live = a.proc.live) (e₂ : ready b.proc.memory = ready a.proc.memory) :
          b.take i W (w.S.desk i).armed (.layer (.sign k r)) = pure none := by
        by_cases c₀ : isBatch b.proc.t
        swap; · exact if_neg fun u => c₀ (isBatch_iff.trans u)
        rw [take_sign b c₀]
        unfold Proc.take; rw [e₁]; dsimp only; rw [e₂, e₀]
        split_ifs with c c'
        · unfold Proc.sign; split
          · rename_i e; exact (n ⟨e₀ ▸ c₀, c, c'.1, c'.2, _, e⟩).elim
          · rfl
        all_goals rfl
    · rw [none' a rfl rfl rfl]; rfl
    · intro a''; rw [none' a'' (by rw [sh.2.2.1]) (by rw [sh.2.2.1]) sh.2.2.public.2.2.1]; exact rights_pure ..
  rcases h.procs i hi p with ⟨hl, -⟩ | ⟨A, A', hl, hr, ok⟩
  · exact shut fun a _ e => by cases hl.symm.trans e
  by_cases go : isBatch A.proc.t ∧ A.proc.live ∧ ready A.proc.memory ∧ (i ∈ A.proc.t.signers → r ∈ (w.S.desk i).armed) ∧ ∃ ts, r.aux = .attempts ts
  swap; · exact shut fun _ _ e _ => by cases hl.symm.trans e; exact go
  obtain ⟨bt, lv, rd, arm, ts, aux⟩ := go
  obtain ⟨fresh, -⟩ | ⟨o, H, fo, esh, sft, at', ps, kn, past, ag, st⟩ := ok.2.2.2.2.2 lv
  · rw [fresh] at rd; cases rd
  obtain ⟨a, κ, share, sent, ab⟩ := A
  obtain ⟨et, ex, rfl⟩ : a.t = o.t ∧ a.sown i = o.x ∧ κ = o.ring := fo
  dsimp only at bt lv rd arm esh at' past ag st
  have bo : isBatch o.t := et ▸ bt
  have er : o.x.rid = a.rid := by rw [← ex]; rfl
  have ad := (recs_admits at'.2.2.1 bo at'.mem).2
  obtain ⟨e, s, -⟩ | ⟨-, sg, rd', gv, eb, b, spent, e₀, e₁, phs⟩ := st
  · exact ((Sent.stage at'.2.2.1 at'.mem s).2.2.2.1 (e ▸ rd)).elim
  let v := base w.g (.hash (Hashed.opening (G := G) a.th false ts r.msg).raw)
  have ld : Loaded a.t i b := et ▸ (Both.loaded_of at' ps bo (et ▸ sg) e₀ rd').1
  have ow : OnBytes.Core.Owned i (w.A o H).2 := at'.1 ▸ owned_at at'.2.2.1 at'.mem
  have sb : a.memory.batch.isSome := by
    rw [eb]; exact Option.isSome_iff_ne_none.2 fun u => by rw [ow.2.2 u 0] at e₀; cases e₀
  have own : OnBytes.Core.Owned i a.memory := by
    refine ⟨eb ▸ ow.1, fun n c e => ?_, fun u => by rw [u] at sb; cases sb⟩
    rcases n with _ | n
    · cases e₁.symm.trans e; exact ld.1
    obtain ⟨u, -⟩ | ⟨c', f', ts', m', u, -, -, -, -, -, -, ⟨-, u'⟩ | ⟨-, Y, u', -⟩ | ⟨-, X, y, rfl, -⟩⟩ := phs n
    · cases u.symm.trans e
    · cases u.symm.trans e; exact u'
    · cases u.symm.trans e; exact (OnBytes.Core.quick_party u').trans ld.1
    · cases u.symm.trans e; exact (phase_form ld X).1
  let A : Seat G := ⟨a, o.ring, share, sent, ab⟩
  have sh := ok.1.mended (i := i) w.B
  generalize eA : w.B.mended i A' = A'' at sh
  obtain ⟨a', κ', share', sent', ab'⟩ := A''
  obtain ⟨rfl, es, sh⟩ : κ' = o.ring ∧ (sent', ab') = (sent, ab) ∧ OnBytes.Core.Shadow a a' := sh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj es
  have et' : a'.t = a.t := by rw [sh.1]
  have take (c : Proc G) (l) (e₁ : c.live = a.live) (e₂ : ready c.memory = ready a.memory) (e₃ : c.t = a.t) :
      c.take i (formOf W) l (w.S.desk i).armed (.sign k r) = c.sign i (formOf W) l k r := by
    unfold Proc.take; rw [e₁, if_neg (not_not.2 lv)]; dsimp only; rw [e₂, e₃, if_pos ⟨rd, arm⟩]
  let l : Shares G := (keyIn a.t).toList.map (i, ·, share)
  let l' : Shares G := (keyIn a'.t).toList.map (i, ·, share')
  have L := lefts_sign (W := W) (g := w.g) (i := i) a sb o.ring l k aux w.s
  have R := rights_sign (i := i) h a' o.ring l' k ⟨.keygen 0, []⟩ 0 aux w.σ
  rw [← take a _ rfl rfl rfl] at L
  rw [← take _ _ (by rw [sh.1]) sh.public.2.2.1 et', show a'.th = a.th by rw [sh.1]] at R
  have pub : l'.map (fun z => (z.1, z.2.1)) = l.map fun z => (z.1, z.2.1) := by simp only [l, l', et', List.map_map]; rfl
  have kin := shade_step (D := formOf W) (o := ora w.g) (κ := 0) (τ := fun _ _ => 0)
    (ok := passing W w.g w.K w.s.made i o.ring v (faceOf a.memory (k + 1))) (c := 0) (κ' := 0) (τ' := fun _ _ => 0)
    (ok' := passing W w.g w.K w.B.made i o.ring v (faceOf a'.memory (k + 1))) (c' := 0) (k := k + 1)
    (y := .inl (.sign r)) sh.2.1 pub nofun own
  have T := sign_true (D := formOf W) (o := ora w.g) (κ := 0) (τ := fun _ _ => 0)
    (ok := passing W w.g w.K w.s.made i o.ring v (faceOf a.memory (k + 1))) (l := l) (c := 0) (k := k) ld
    (by rw [eb, et, Both.A, batch_at bo]; exact OnBytes.Core.batch_task ad) sb e₁ aux
  dsimp only [leftAns, rightAns] at L R kin T
  generalize Hop.eval _ (Sessions.step (V := Unit) (formOf W).level i l 0 a.memory (k + 1) _) = y at L kin T
  generalize Hop.eval _ (Sessions.step (V := Unit) (formOf W).level i l' 0 _ (k + 1) _) = y' at R kin
  obtain ⟨⟨y₁, y₂⟩, y₃⟩ := y
  obtain ⟨⟨z₁, z₂⟩, z₃⟩ := y'
  have tr : True' w.g [(.inl (.opening a.th false ts r.msg), v)] [] := ⟨fun _ u => by cases List.mem_singleton.1 u; rfl, nofun⟩
  have nc : ∀ c u, (Sum.inr (.inr (.inl c)), u) ∉ ([(.inl (.opening a.th false ts r.msg), v)] : Seen G) := fun _ _ u => by cases List.mem_singleton.1 u
  have L₀ := take_sign (W := W) (i := i) A bt (w.S.desk i).armed k r
  have R₀ := take_sign (W := W) (i := i) ⟨a', o.ring, share', sent', ab'⟩ (et' ▸ bt) (w.S.desk i).armed k r
  obtain ⟨rfl, -⟩ | ⟨rfl, rfl, free, rfl, req, f₁, f₂, f₃, f₄, f₅⟩ := T
  · obtain rfl : z₁ = .quiet := by
      obtain ⟨u, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, _, _, u, -⟩ := kin.1
      exacts [u.symm, (nomatch u), (nomatch u)]
    refine Both.steps_none h (Nat.le_succ m) hi fun a₀ a₀' hl₀ hr₀ _ => ?_
    cases hl.symm.trans hl₀; cases hr.symm.trans hr₀
    refine ⟨_, by rw [L₀, lefts, runs_map]; exact congrArg (fun y => (Option.map _ y.1, y.2)) L, tr, nc, fun _ => ?_⟩
    rw [eA]; dsimp only; rw [R₀, Hop.via_map]; exact rights_map _ R
  obtain ⟨z, rfl⟩ : ∃ z, z₁ = .sent z := by
    obtain ⟨-, u | ⟨_, u⟩⟩ | ⟨_, _, -, u⟩ | ⟨_, _, _, _, u, -⟩ := kin.1
    exacts [(nomatch u), (nomatch u), ⟨_, u⟩, (nomatch u)]
  obtain ⟨nil, s', hd, ec, -⟩ := phase_nil (D := formOf W) (o := ora w.g) (ts := ts) (msg := r.msg) ld
  let m₁ : Memory G := { a.memory with phases := (update (update a.memory.phases 0 (some (spend (fun n => spent n ∨ n ∈ ts) b))) (k + 1)
    (some (phaseAt (formOf W) (ora w.g) a.t b ts r.msg []).2)) }
  let c : Proc G := { a with memory := m₁, phase := update a.phase k (v, v) }
  let c' : Proc G := { a' with th := a.th, memory := z₃, phase := update a'.phase k (v, v) }
  let C : Seat G := ⟨c, o.ring, share, sent', ab'⟩
  let C' : Seat G := ⟨c', o.ring, share', sent', ab'⟩
  let fm := faceOf m₁ (k + 1)
  have ef : fm = faceAt (phaseAt (formOf W) (ora w.g) a.t b ts r.msg []).2 := by simp only [fm, faceOf, m₁, update_self]
  have ech : echoIn m₁ (k + 1) = a.t.holders := by simp only [echoIn, lastOf, m₁, update_self, Option.mem_def.1 hd, Option.map_some, Option.elim_some, ec]
  have inf : i ∈ fm.echo := by rw [face_echo, ech]; exact sg
  have made : madeOn W i o.ring v (k + 1) ((Response.sent {}, fun _ => 0), m₁) =
      ((List.finRange G.n).map fun j => (o.ring j, i, j, v, W.said fm i 0)).reverse := by
    simp only [madeOn, madeBy, ech, if_pos sg, List.map_reverse, List.map_map]; rfl
  have shc : OnBytes.Core.Shadow c c' := ⟨by simp only [c, c']; rw [sh.1], kin.2, sh.2.2⟩
  have dc : c.depth ≠ 0 := by simp [Proc.depth, c, m₁, sb]
  have st : stamp A C = some (a.t, a.rid, a.age) := if_neg dc
  have agc : aged A C = ⟨{ c with age := a.age + 1 }, o.ring, share, sent', ab'⟩ := by rw [aged, if_neg dc]
  have agc' : aged ⟨a', o.ring, share', sent', ab'⟩ C' = ⟨{ c' with age := a.age + 1 }, o.ring, share', sent', ab'⟩ := by
    rw [aged, if_neg (shc.public.1 ▸ dc)]; dsimp only; rw [sh.1]
  refine Both.steps_shell (wd := .clear {} (tagsOn W w.g w.K i o.ring v fm {})) (b := C) (y := none) h hl hr
    (by rw [L₀, lefts, runs_map]; exact congrArg (fun y => (Option.map _ y.1, y.2)) L) fun Ap bu cp => ?_
  rw [eA]
  refine ⟨.clear z 0, C', none, (w.signed i o.ring v a.age fm).B, w.d, w.z, w.u, w.used, w.fedX, (w.signed i o.ring v a.age fm).opened, w.fedY, w.told,
    by rw [R₀, Hop.via_map]; exact rights_map _ R, by rw [st, stamp, if_neg (shc.public.1 ▸ dc)]; dsimp only [C']; rw [shc.1, sh.1], ⟨rfl, rfl⟩, fun d l => ?_, ?_⟩
  · have e₃ : faceOf z₃ (k + 1) = fm := kin.2.face _
    have T : acts w.g (tagged i o.ring v fm {}) (Both.shell w.B d l) w.σ =
        .pure ((tagsOn W w.g w.K i o.ring v fm {}, Both.shell (w.signed i o.ring v a.age fm).B d l), w.σ) := by
      simp only [tagged, tagsOn, if_pos inf]
      refine (acts_then _ (acts_get ..)).trans ?_
      refine (acts_then _ (acts_lift _ (rights_each (v := fun j => echo w.g w.K i o.ring j true v (W.said fm i 0)) fun j => rights_echoAt (b := Both.shell w.B d l) h.static.shown ..))).trans ?_
      exact (acts_then _ (acts_set ..)).trans (acts_pure ..)
    simp only [truly, agc', c', update_self, e₃]
    exact (acts_then (fun y => pure (Word.clear {} y)) T).trans (acts_pure ..)
  let e : Event (layered W) := .step i run (.inr (.give p (.layer (.sign k r)))) (spoke' i (.clear {} (tagsOn W w.g w.K i o.ring v fm {})) A C none) []
  let w₁ := w.grown i p (hashed w.s [(.inl (.opening a.th false ts r.msg), v)]) e
  obtain ⟨Vw, hW⟩ : _ ∧ w₁.Inv m := (h.mono (Nat.le_succ m)).grow_hashed (p := p) Ap.1 tr nc rfl
  have ages' : ages w₁.S.log i a.rid = a.age :: ages w.S.log i a.rid := by
    show ages (w.S.log.add e) _ _ = _
    simp only [e, spoke', st]; exact ages_step ..
  have dup (l : w₁.Line i a.rid) : a.age ∉ ages w.S.log i a.rid := by
    rw [Both.Line, ages'] at l; exact (List.nodup_cons.1 l).1
  have bg : w₁.Began i false v o a.th H b ts r.msg := ⟨at'.ext Vw, ps, bo, et ▸ sg, kn, e₀, rd', gv, nofun, .head _⟩
  have agW : w₁.Aged i a.rid (a.age + 1) := fun n u => by
    rw [ages']; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (ag n u)) fun u => u ▸ .head _
  obtain ⟨pool, res⟩ := ld.2.2.2.2.2
  have desc (l : w₁.Line i a.rid) (f' v' o' th' H' b' ts' m') (b₀ : w₁.Began i f' v' o' th' H' b' ts' m') (s₀ : w.Opened f' v' i)
      (e₅ : o'.x.rid = a.rid) : a.th = th' ∧ ∀ τ ∈ ts', Both.Spent A τ := by
    obtain ⟨-, -, -, -, -, -, q₇, q₈⟩ := h.phases.opened i f' v' o' th' H' b' ts' m' (h.began_old Vw s₀ b₀) s₀
    have lt : w.opened (v', i) < a.age := not_le.1 fun u => dup l (e₅ ▸ q₇ _ (Nat.lt_succ_of_le u))
    have := (q₈ (e₅ ▸ Both.Line.ext Vw l)).1 p A hl lv (by simp [A, Proc.depth, sb]) e₅.symm lt
    exact ⟨this.1, this.2.2⟩
  obtain ⟨I, up⟩ := hW.signed (n := a.age) (fc := fm) Ap.1 bg (et ▸ ef) (fun sgn S key k' u => by
      obtain ⟨S₀, key₀, K₀, q⟩ := ld.2.2.2.1
      obtain ⟨K', q', -⟩ := Task.after_batch q
      cases (et ▸ q').symm.trans u
      have : l.map (·.2.1) = [key] := by simp only [l, q, keyIn]; rfl
      have e₉ := req _ key k' (et ▸ u)
      rw [this] at e₉
      have e₈ : w₁.Did i r := ((h.static.armed i).2 r (arm (et ▸ sgn))).ext Vw
      rw [e₉, et] at e₈; exact e₈) f₁ f₂ f₃ f₅ (er ▸ agW)
    (fun l q c₀ u lv₀ d₀ r₀ lt => by
      have : q ≠ p := by rintro rfl; simp [w₁, Both.grown, Both.ext] at u
      simp only [w₁, Both.grown, Both.ext, update_self, update_of_ne this] at u
      obtain ⟨n, -⟩ | ⟨_, _, n, -, ok₀⟩ := h.procs i hi q <;> cases u.symm.trans n
      obtain ⟨fr, -⟩ | ⟨_, _, -, -, -, -, -, -, -, ag₀, -⟩ := ok₀.2.2.2.2.2 lv₀
      · rw [fr] at d₀; exact d₀ rfl
      · exact dup (er ▸ l) ((show c₀.proc.rid = a.rid from r₀.trans er) ▸ ag₀ _ lt))
    fun l f' v' o' th' H' b' ts' m' b₀ s₀ e₅ => ⟨(desc (er ▸ l) _ _ _ _ _ _ _ _ b₀ s₀ (e₅.trans er)).1.symm, fun τ u u' => by
      have := (desc (er ▸ l) _ _ _ _ _ _ _ _ b₀ s₀ (e₅.trans er)).2 τ u' _ e₁ { pool with image := fun n => if spent n then none else pool.image n } (by simp [spend, res])
      exact f₅ pool (by rw [res]; rfl) τ u (by simpa [f₄ τ u] using this)⟩
  have here : (w₁.signed i o.ring v a.age fm).Spoke v i {} := lookup_at
  have rdc : ready m₁ := by simp [ready, m₁, spend, res]
  let F : Seat G := ⟨{ c with age := a.age + 1 }, o.ring, share, sent', ab'⟩
  let F' : Seat G := ⟨{ c' with age := a.age + 1 }, o.ring, share', sent', ab'⟩
  have more (τ) (u : τ ∈ ts ∨ Both.Spent A τ) : Both.Spent F τ := by
    rintro _ ⟨⟩ q mq
    simp only [spend, res, Option.map_some, Option.join_some, Option.mem_def, Option.some.injEq] at mq
    subst mq; dsimp only; split_ifs with d
    · rfl
    have := u.resolve_left (fun u => d (.inr u)) _ e₁ { pool with image := fun n => if spent n then none else pool.image n } (by simp [spend, res])
    simpa [show ¬ spent τ from fun u => d (.inl u)] using this
  have other (n) (d : n ≠ k) (u : (a.memory.phases (n + 1)).isSome) : (a.phase n).1 ≠ v := fun e => by
    obtain ⟨u', -⟩ | ⟨q, f', ts', m', -, r₂, -, -, -, r₆, -⟩ := phs n
    · rw [u'] at u; cases u
    obtain ⟨-, -, rfl, -⟩ := Both.opens_eq Ap.1 (List.mem_append_right _ (e ▸ r₂)) bg.op
    obtain ⟨τ, u⟩ := List.exists_mem_of_ne_nil _ f₁
    have := r₆ τ u _ e₁ { pool with image := fun n => if spent n then none else pool.image n } (by simp [spend, res])
    exact f₅ pool (by rw [res]; rfl) τ u (by simpa [f₄ τ u] using this)
  have qk : a.quick k = none := by
    obtain ⟨-, u⟩ | ⟨q, -, -, -, u, -⟩ := phs k
    exacts [u, by cases free.symm.trans u]
  refine (fun J : ((w₁.signed i o.ring v a.age fm).seated i p F F').Inv m => ?_) <| I.seat (p := p) Ap.1 hi (a := F) (a' := F')
    ⟨⟨rfl, rfl, by dsimp only [F, F']; rw [shc.1], shc.2⟩, ok.2.1, ok.2.2.1, .tail _ ok.2.2.2.1, ok.2.2.2.2.1, fun _ => .inr ⟨o, H, ⟨et, ex, rfl⟩, esh, fun u => (u bo).elim,
      bg.1, bg.2.1.signed, kn, past, agW, .inr ⟨bt, sg, rd', gv, eb, b, _, e₀, rfl, fun n => ?_⟩⟩⟩ ⟨fun f' v' o' th' H' b' ts' m' b₀ s₀ l _ _ e₅ _ => ?_,
    fun v' v₀ o' th' H' b' ts' m' Y s₀ b₀ sm l _ _ e₅ lt => ?_⟩
  · rw [agc, agc', made]
    simp only [Both.seated, Both.signed, w₁, Both.grown, Both.ext, update_self, update_idem, h.static.log] at J ⊢
    exact J
  · by_cases d : n = k
    · subst d
      refine .inr ⟨_, false, ts, r.msg, update_self .., by simp [F, c, Both.signed, w₁, Both.grown, Both.ext], ?_, by simp [F, c, qk], nofun, fun τ u => more τ (.inl u), fun k' u e => ?_,
        .inr (.inr ⟨nofun, [], {}, rfl, nil, by simp only [F, c, update_self]; exact .first, by simp only [F, c, update_self]; exact here, fun u => (u rfl).elim⟩)⟩
      · show ((w₁.signed i o.ring v a.age fm).B.said.lookup ((c.phase n).1, i)).isSome
        simp only [c, update_self]; rw [show _ = _ from here]; rfl
      · by_contra d
        exact other k' d (by simpa [F, c, m₁, d] using u) (by simpa [F, c, update_of_ne d] using e)
    · have e₆ : m₁.phases (n + 1) = a.memory.phases (n + 1) := by simp [m₁, d]
      have e₇ : c.phase n = a.phase n := update_of_ne d ..
      refine (phs n).imp (fun u => ⟨e₆.trans u.1, u.2⟩) fun ⟨q, f', ts', m', r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ => ⟨q, f', ts', m', e₆.trans r₁, e₇ ▸ .tail _ r₂, ?_, r₄, r₅,
        fun τ u => more τ (.inr (r₆ τ u)), fun k' u e => ?_,
        r₈.imp_right (·.imp (fun ⟨s₀, Y, s₁, s₂, s₃, s₄⟩ => ⟨s₀, Y, s₁, s₂, e₇ ▸ s₃.mono (List.subset_cons_self ..), e₇ ▸ s₄⟩)
          fun ⟨s₀, X, y, s₁, s₂, s₃, s₄, s₅⟩ => ⟨s₀, X, y, s₁, s₂, e₇ ▸ s₃.mono (List.subset_cons_self ..), e₇ ▸ up _ _ _ s₄, e₇ ▸ s₅⟩)⟩
      · show (w₁.signed i o.ring v a.age fm).Opened f' (c.phase n).1 i
        rw [e₇]; cases f'
        swap; · exact r₃
        obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.said.lookup ((a.phase n).1, i)).isSome from r₃)
        show ((w₁.signed i o.ring v a.age fm).B.said.lookup ((a.phase n).1, i)).isSome
        rw [show _ = _ from up _ _ _ u]; rfl
      · by_cases d' : k' = k
        · subst d'
          exact (other n d (by rw [r₁]; rfl) (by simpa [F, c, update_of_ne d] using e.symm)).elim
        · exact r₇ k' (by simpa [F, c, m₁, d'] using u) (by simpa [F, c, update_of_ne d, update_of_ne d'] using e)
  · by_cases d : (v', i) = (v, i)
    · cases d
      obtain ⟨rfl, -, rfl, -⟩ := Both.opens_eq Ap.1 b₀.op bg.op
      exact ⟨rfl, rdc, fun τ u => more τ (.inl u)⟩
    · have s₁ : w.Opened f' v' i := by
        cases f'; exacts [(show ((w₁.signed i o.ring v a.age fm).B.said.lookup (v', i)).isSome → (w.B.said.lookup (v', i)).isSome from fun s => (lookup_ne d ▸ s :)) s₀, s₀]
      have := desc (e₅ ▸ l :) f' v' o' th' H' b' ts' m' (hW.began_gave Ap.1 b₀ b₀.1 b₀.gv b₀.arm b₀.rd b₀.op) s₁ e₅.symm
      exact ⟨this.1, rdc, fun τ u => more τ (.inr (this.2 τ u))⟩
  · have ee : e = .step i run (.inr (.give p (.layer (.sign k r)))) ⟨.clear {} (tagsOn W w.g w.K i o.ring v fm {}), [], some (a.t, a.rid, a.age), none, [], none, []⟩ [] := by
      simp only [e, spoke', st]; rfl
    have b₁ := hW.began_gave Ap.1 b₀ b₀.1 b₀.gv b₀.arm b₀.rd b₀.op
    replace l : w₁.Line i o'.x.rid := l
    simp only [w₁, Both.grown, ee] at b₁ l
    simp only [spoke', st, Option.map_none] at Vw
    obtain ⟨k', e₆, q, e₇, e₈⟩ := h.told_step (a := A) hl lv (by simp [A, Proc.depth, sb]) Vw v' v₀ o' th' H' b' ts' m' Y s₀ b₁ sm l e₅ lt
    have d : k' ≠ k := by rintro rfl; cases free.symm.trans e₇
    exact ⟨k', by simpa [F, c, update_of_ne d] using e₆, q, by simpa [F, c, m₁, d] using e₇, e₈⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
