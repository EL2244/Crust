import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.Steps
/-! # Each step keeps the gate -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Gate
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {w w' : Both W} {m m' : ℕ} {i : Party G}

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
theorem early_all {t : Task G} (kb : ¬ isBatch t) {n} (e : n + 1 = writeK t) : 7 ≤ n ∧ storers t = G.members (target t) := by
  have := lock_lt t
  cases t with
  | batch => exact (kb rfl).elim
  | _ => exact ⟨by omega, rfl⟩
/-- A party that has passed more than n replies after the first stood with an open message after n of them. -/
theorem back_to (h : w.Inv m) (A : w.s.seen.Apart) {n} (pos : n ≠ 0) : ∀ (k : ℕ) {o v} {H : Path G}, H.length = n + k + 1 → w.At i o v H → w.Passed i o H →
    ∃ o' v' H', w.At i o' v' H' ∧ w.Open i o' v' H' ∧ H'.length = n ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid := by
  intro k
  induction k with
  | zero =>
    intro o v H len a ps
    rcases H with _ | ⟨e, H⟩
    · cases len
    exact ⟨o, _, H, a.tail.1, (ps e H rfl).2.2.2.1, Nat.succ.inj len, rfl, rfl⟩
  | succ k ih =>
    intro o v H len a ps
    rcases H with _ | ⟨e, H⟩
    · cases len
    have ln : H.length = n + k + 1 := Nat.succ.inj len
    obtain ⟨fm, ef⟩ := Option.isSome_iff_exists.1 ((ps e H rfl).2.2.2.1.resolve_left fun c => by rw [c] at ln; cases ln).1
    obtain ⟨o₁, r₁, H₁, a₁, p₁, -⟩ := h.records.view _ i fm ef
    obtain ⟨c₁, c₂, -, -, c₃, -⟩ := a₁.across A a.tail.1
    obtain ⟨o', v', H', x, y, z, u₁, u₂⟩ := ih (c₃.trans ln) a₁ p₁
    exact ⟨o', v', H', x, y, z, u₁.trans c₁, u₂.trans c₂⟩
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
theorem gated_step (h : w.Inv m) (hi : i ∉ G.corrupt) (k : Marked w.S.log w.s.seen) (gt : Gated w.S.log) {B : Books W} {d z u us fx op fy tl}
    (h' : Both.Inv ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, fy, tl⟩ m') (f' : Both.Fine ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, fy, tl⟩) :
    Gated (w.seats i run x).log := by
  intro l j r x' y n l' e key st
  rcases l with _ | ⟨c, l⟩
  swap; · exact gt l j r x' y n l' (List.cons.inj e).2 key st
  obtain ⟨e₁, rfl⟩ := List.cons.inj e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Event.step.inj e₁
  have V := Both.onto_step w i x (B := B) (d := d) (z := z) (u := u) (us := us) (fx := fx) (op := op) (fy := fy) (tl := tl) (L := (w.seats i run x).log)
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
  · have := (early_all kb' len).1; simp at this
  obtain ⟨at₀, -, list, vw'⟩ := at₁.tail
  obtain ⟨eb, -⟩ := Hashed.view.inj (A.eq vw' vw)
  obtain ⟨c₁, c₂, -, -, c₃, -⟩ := at₀.across A (eb ▸ V.at' _ _ _ _ at')
  obtain ⟨five, sr⟩ := early_all kb' len
  have et' : b.t = o'.t := et.trans (eo.symm.trans c₁.symm)
  have er' : b.rid = o'.x.rid := er.trans (ro.symm.trans c₂.symm)
  refine ⟨b.t, b.rid, a.proc.age, mk.trans (if_neg (dp bs)), fun c => kb' (et' ▸ isBatch_iff.trans c), ?_, ?_, ?_, ?_, et' ▸ at₁.2.2.1, fun k mk => ?_, fun j mj q hq => ?_⟩
  · rw [et', ← sr, ← at₁.1]; exact sto
  · rw [et', ← sr]; exact cm
  · rw [er']; exact no
  · rw [et', er']; exact kn
  · rw [et'] at mk
    have u := key_kept kb' at₁.2.2.1 at₁.mem ((wrote_key kb').symm.trans wr) k mk
    exact Prod.ext u.1 u.2
  obtain ⟨o₄, v₄, H₄, at₄, op₄, len₄, t₄, r₄⟩ := back_to (n := 4) h' A (by decide) (H₀.length - 4) (by rw [List.length_cons] at five ⊢; omega) at₁ ps
  obtain ⟨fm, ef⟩ := Option.isSome_iff_exists.1 (op₄.gave (fun c => by rw [c] at len₄; cases len₄) (g := j) (by rw [len₄, t₄, tagging_early kb' le_rfl, ← et']; exact mj))
  obtain ⟨oj, rj, Hj, atj, -, -, -, -, aged, -⟩ := h'.records.view _ j fm ef
  obtain ⟨-, d₂, -, -, d₃, -⟩ := atj.across A at₄
  obtain ⟨t', rr, xx, yy, nn, me, mm⟩ := mem_ages (aged q (by rw [d₃, len₄]; exact hq))
  obtain ⟨n₁, u₁⟩ := k' _ _ _ _ _ _ _ _ me mm
  obtain ⟨n₂, -, -, u₂, -⟩ := at₀.named
  rw [d₂, r₄] at u₁ mm
  obtain ⟨rfl, -⟩ := Hashed.rid.inj (A.eq u₁ u₂)
  obtain c | c := List.mem_cons.1 me
  · obtain ⟨-, -, -, rfl, -⟩ := Event.step.inj c
    have := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (mm.symm.trans (mk.trans (if_neg (dp bs)))))).2).2
    rw [ag, ← c₃] at this
    replace five : 7 ≤ H₀.length + 1 := five
    omega
  · exact ⟨rr, xx, yy, nn, c, by rw [et', er']; exact mm⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Gate
