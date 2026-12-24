import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Steps
/-! # Each step keeps the gate -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.Gate
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {w w' : Both W} {m m' : ℕ} {i : Party G}

section Same
variable {g : Fix G} {o : Origin G} {σ : Streams G} {S key ρ} (et : o.t = .reshare S key ρ) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t)
include et ok mem
theorem head_writes {H : Path G} (s : Goes g o σ H) (lt : H.length + 1 < writeK o.t) :
    ∀ p ∈ headOf (keyRun g o σ H).2.1, Writing o.t (· = { key with runNo := code o.x.rid, committee := ρ }) none (H.length + 1) p := by
  have kb : ¬ isBatch o.t := by rw [et]; nofun
  have lk := lock_lt o.t
  induction H with
  | nil => intro p u; have := (s.head kb ok mem).1 (by rw [u]; rfl); simp at *; omega
  | cons e H ih =>
    have hd := s.tail.head kb ok mem; have hn := s.head kb ok mem
    intro p u
    rcases key_step (e := e) kb mem s.tail (s.tail.cases kb ok mem) with w | w | ⟨-, w⟩
    · obtain ⟨b, s⟩ := s; rw [w.1] at s; cases s
    · simp [headOf, w.1 0] at u
    have fin {q : PostCommit G (Option ReadyBatch)} {own} (wr : Writing o.t (· = { key with runNo := code o.x.rid, committee := ρ }) none ((e :: H).length + 1) q) :
        Writing o.t (· = { key with runNo := code o.x.rid, committee := ρ }) none ((e :: H).length + 1) (stow (ora g) own q).1 := by
      rcases stores_stow (ω := ora g) wr own with v | ⟨_, _, v, z⟩ | ⟨n, -⟩
      · rw [v]; trivial
      · rw [v]; exact z
      · omega
    rcases w with ⟨own, w₁, w₂⟩ | ⟨x, m, k, -, w₁, w₂, -⟩ <;> cases w₂.symm.trans u
    · have : (e :: H).length + 1 = lockK o.t + 1 := by
        have a := mt hd.2 (by rw [w₁]; nofun); have b := hn.1 (by rw [w₂]; rfl); rw [List.length_cons] at *; omega
      refine fin ?_
      rw [this]; revert mem; rw [et]; exact fun mem => (stores_reshare mem (code o.x.rid)).map fun _ => none
    · exact fin ((ih s.tail (by rw [List.length_cons] at lt; omega) _ w₁).2 _ _)
/-- A resharing stores the public key of its task. -/
theorem wrote_same {H : Path G} {y} (w : (keyRun g o σ H).2.2 = some y) : (y.1.rho, y.1.t) = (key.rho, key.t) := by
  have kb : ¬ isBatch o.t := by rw [et]; nofun
  rcases H with _ | ⟨e, H⟩
  · cases w
  obtain ⟨s, -, n, c, m, k, -, hd, -, st⟩ := wrote_from kb ok mem w
  rcases stores_stow (ω := ora g) ((head_writes et ok mem s (by omega) _ hd).2 e.1 e.1.list) c.own with v | ⟨_, _, v, -⟩ | ⟨-, z, _, e, v⟩ <;> rw [v] at st
  · cases st
  · cases st
  rw [← show z = y.1 from congrArg Prod.fst (Option.some.inj st), show z = _ from e]
end Same
/-- The log of hashes holds the task of each identifier that a step showed. -/
def Marked (L : Log (layered W)) (l : Seen G) : Prop := ∀ j run x y notes t rid n, .step j run x y notes ∈ L.events → y.mark = some (t, rid, n) → ∃ u, (.inl (.rid t u), rid) ∈ l
/-- A live process is new, or stands on its hash. -/
theorem stands (h : w.Inv m) (hi : i ∉ G.corrupt) {p a} (e : (w.S.desk i).procs p = some a) (lv : a.proc.live) : a.proc.memory = {} ∨ ∃ o H, w.At i o a.proc.th H ∧ o.t = a.proc.t ∧
    o.x.rid = a.proc.rid ∧ (¬ isBatch a.proc.t → a.proc.memory.batch.isSome ∧ a.proc.age = H.length + 1) := by
  obtain ⟨u, -⟩ | ⟨b, b', u, -, ok⟩ := h.procs i hi p
  · cases e.symm.trans u
  cases e.symm.trans u
  obtain ⟨f, -⟩ | ⟨o, H, fo, -, -, at', -, -, -, -, st⟩ := ok.2.2.2.2.2 lv
  · exact .inl (by rw [f])
  refine .inr ⟨o, H, at', fo.1.symm, (congrArg (·.rid) fo.2.1).symm, fun kb => ?_⟩
  obtain ⟨em, sn, ag, -⟩ | ⟨bt, -⟩ := st
  · exact ⟨em ▸ (sn.stage at'.2.2.1 at'.mem).2.2.2.2.1, ag⟩
  · exact (kb bt).elim
theorem mem_ages {L : Log (layered W)} {j rid k} (h : k ∈ ages L j rid) : ∃ t, TookStep L.events j t rid k := by
  obtain ⟨e, me, u⟩ := List.mem_filterMap.1 h
  rcases e with ⟨j', run, x, ⟨wd, c, _ | ⟨t, r, n⟩, st, nm, tu⟩, notes⟩ | _ <;> dsimp only at u
  · cases u
  · split_ifs at u with c; cases u; obtain ⟨rfl, rfl⟩ := c; exact ⟨t, run, x, _, notes, me, rfl⟩
  · cases u
theorem early_all {t : Task G} (kb : ¬ isBatch t) {n} (e : n + 1 = writeK t) : tagging t n = everyone t ∧ 5 ≤ n ∧ storers t = G.members (target t) := by
  cases t with
  | batch => exact (kb rfl).elim
  | keygen ρ => exact ⟨(tagging_keygen ..).trans (union_empty _).symm, by replace e : n + 1 = 27 := e; omega, rfl⟩
  | reshare =>
    obtain rfl : n = 5 := by replace e : n + 1 = 6 := e; omega
    exact ⟨rfl, le_rfl, rfl⟩
variable {run : ℕ} {x : Command (types G Unit) ⊕ Order G}
theorem marked_step (h : w.Inv m) (hi : i ∉ G.corrupt) (k : Marked w.S.log w.s.seen) : Marked (w.seats i run x).log (w.left i x).2.seen := by
  have gr := (grown_runs (g := w.g) (i := i) ((w.S.desk i).step i W x) w.s).seen
  intro j r x' y n t rid c u e
  obtain u | u := List.mem_cons.1 u
  swap; · exact (k _ _ _ _ _ _ _ _ u e).imp fun _ v => gr v
  obtain ⟨rfl, -, -, rfl, -⟩ := Event.step.inj u
  obtain ⟨v, -⟩ | ⟨p, a, b, ea, ⟨lv, et, tr⟩, v, -⟩ := step_shows (g := w.g) (i := j) (s := w.s) (W := W) (w.S.desk j) x
  · cases e.symm.trans v
  replace v := e.symm.trans v
  split_ifs at v with d; cases v
  rw [et]
  obtain tr | ⟨er, new⟩ := tr
  · exact tr
  obtain f | ⟨o, H, at', eo, ro, -⟩ := stands h hi ea lv
  · exact (d (by rw [Proc.depth, new f]; rfl)).elim
  obtain ⟨nonces, -, -, u, -⟩ := at'.named
  exact ⟨nonces, gr (by rw [er, ← eo, ← ro]; exact u)⟩
theorem gated_step (h : w.Inv m) (hi : i ∉ G.corrupt) (k : Marked w.S.log w.s.seen) (gt : Gated w.S.log) {B : Books W} {d z u us fx op}
    (h' : Both.Inv ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op⟩ m') (f' : Both.Fine ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op⟩) :
    Gated (w.seats i run x).log := by
  intro l j r x' y n l' e key st
  rcases l with _ | ⟨c, l⟩
  swap; · exact gt l j r x' y n l' (List.cons.inj e).2 key st
  obtain ⟨e₁, rfl⟩ := List.cons.inj e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Event.step.inj e₁
  have V := Both.onto_step w i x (B := B) (d := d) (z := z) (u := u) (us := us) (fx := fx) (op := op) (L := (w.seats i run x).log)
  have k' := marked_step (run := run) (x := x) h hi k
  have A := f'.1.1
  obtain ⟨-, v⟩ | ⟨p, a, b, ea, ⟨lv, et, -⟩, mk, v⟩ := step_shows (g := w.g) (i := i) (s := w.s) (W := W) (w.S.desk i) x
  · cases (show _ = some key from st).symm.trans v
  obtain ⟨⟨er, wa, kb, dp, r₀, u₀, vw⟩, nm⟩ := v (Option.isSome_iff_exists.2 ⟨key, st⟩)
  replace kb : ¬ isBatch a.proc.t := fun c => kb (isBatch_iff.symm.trans c)
  obtain f | ⟨o, H, at', eo, ro, more⟩ := stands h hi ea lv
  · exact (waits_new wa f).elim
  obtain ⟨bs, ag⟩ := more kb
  obtain ⟨zz, mz⟩ := (f'.2.2.2 i run x _ [] (.head _)).2 key st
  obtain ⟨-, o', v', H', at₁, ps, wr, -, -, en⟩ := h'.stores.made i hi _ mz
  obtain rfl : v' = b.th := List.ofFn_injective (en.symm.trans nm)
  have kb' := (wrote_sent (W := W) at₁.2.2.1 at₁.mem wr).1
  obtain ⟨-, len, sto, -, -, no, cm, kn, -⟩ := key_wrote kb' at₁.2.2.1 at₁.mem ((wrote_key kb').symm.trans wr)
  rcases H' with _ | ⟨e₀, H₀⟩
  · have := (early_all kb' len).2.1; simp at this
  obtain ⟨at₀, -, list, vw'⟩ := at₁.tail
  obtain ⟨eb, -⟩ := Hashed.view.inj (A.eq vw' vw)
  obtain ⟨c₁, c₂, -, -, c₃, -⟩ := at₀.across A (eb ▸ V.at' _ _ _ _ at')
  obtain ⟨tg, five, sr⟩ := early_all kb' len
  have et' : b.t = o'.t := et.trans (eo.symm.trans c₁.symm)
  have er' : b.rid = o'.x.rid := er.trans (ro.symm.trans c₂.symm)
  refine ⟨b.t, b.rid, a.proc.age, mk.trans (if_neg (dp bs)), fun c => kb' (et' ▸ isBatch_iff.trans c), ?_, ?_, ?_, ?_, et' ▸ at₁.2.2.1, fun k mk => ?_, fun j mj q hq => ?_⟩
  · rw [et', ← sr, ← at₁.1]; exact sto
  · rw [et', ← sr]; exact cm
  · rw [er']; exact no
  · rw [et', er']; exact kn
  · rw [et'] at mk
    rcases ez : o'.t with _ | _ | ⟨S, k', ρ⟩ <;> rw [ez] at mk
    · cases mk
    · exact (kb' (by rw [ez]; rfl)).elim
    · cases mk; exact wrote_same ez at₁.2.2.1 at₁.mem ((wrote_key kb').symm.trans wr)
  have ne : H₀ ≠ [] := fun c => by subst c; simp at five
  obtain ⟨-, -, -, op', -⟩ := ps e₀ H₀ rfl
  obtain ⟨fm, ef⟩ := Option.isSome_iff_exists.1 (op'.gave ne (g := j) (by rw [show H₀.length + 1 = (e₀ :: H₀).length from rfl, tg, ← et']; exact mj))
  obtain ⟨oj, rj, Hj, atj, -, -, -, -, aged, -⟩ := h'.records.view _ j fm ef
  obtain ⟨-, d₂, -, -, d₃, -⟩ := atj.across A at₀
  obtain ⟨t', rr, xx, yy, nn, me, mm⟩ := mem_ages (aged q (by rw [d₃]; exact hq.trans_le five))
  obtain ⟨n₁, u₁⟩ := k' _ _ _ _ _ _ _ _ me mm
  obtain ⟨n₂, -, -, u₂, -⟩ := at₀.named
  rw [d₂] at u₁ mm
  obtain ⟨rfl, -⟩ := Hashed.rid.inj (A.eq u₁ u₂)
  obtain c | c := List.mem_cons.1 me
  · obtain ⟨-, -, -, rfl, -⟩ := Event.step.inj c
    have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (mm.symm.trans (mk.trans (if_neg (dp bs)))))).2).2
    rw [ag, ← c₃] at this
    replace five : 5 ≤ H₀.length + 1 := five
    omega
  · exact ⟨rr, xx, yy, nn, c, by rw [et', er']; exact mm⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.Gate
