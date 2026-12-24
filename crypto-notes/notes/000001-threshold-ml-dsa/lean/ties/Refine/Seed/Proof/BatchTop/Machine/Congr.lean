import Refine.Seed.Proof.BatchTop.Machine.Reading
import Refine.Seed.Proof.BatchTop.Machine.Holds

/-! # What a call changes of the game's state, and what a quiet round gives -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st}

/-! ## The ghost -/
section Ghost
variable {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G}
theorem step_act (g : Host F (τ G)) (σ : Scene F (τ G)) {a : Act F (τ G)} (h : ¬ Bare (G := G) (.act a)) :
    (g.step σ a).mem = σ.mem ∧ (σ.exposed ⊆ σ.corrupt → (g.step σ a).exposed ⊆ (g.step σ a).corrupt) := by
  cases a with
  | round => exact absurd trivial h
  | fix => exact absurd trivial h
  | erase => exact ⟨rfl, id⟩
  | corrupt j =>
    unfold Host.step
    dsimp only
    split
    · exact ⟨rfl, fun k => k.trans (@subset_insert _ (_) _ _)⟩
    split
    · exact ⟨rfl, fun k => @insert_subset_insert _ (_) _ _ _ k⟩
    · exact ⟨rfl, id⟩
theorem step_round (g : Host F (τ G)) (σ : Scene F (τ G)) (j x) : (g.step σ (.round j x)).corrupt = σ.corrupt ∧
    (∀ l ≠ j, (g.step σ (.round j x)).mem l = σ.mem l) ∧
    ∀ m' o, g.out σ j x = some (m', o) → (g.step σ (.round j x)).mem j = m' := by
  unfold Host.step
  dsimp only
  split
  · rename_i e; exact ⟨rfl, fun _ _ => rfl, fun _ _ k => by rw [e] at k; cases k⟩
  · rename_i e
    refine ⟨rfl, fun l k => dif_neg k, fun _ _ k => ?_⟩
    rw [e] at k; cases k
    exact dif_pos rfl
theorem game_keeps (c : _root_.Seed.Phase.Real.DCall (frame G).toCore Dig) (σ : Scene F (τ G)) (h : ¬ Bare c) :
    let σ' := (_root_.Seed.Phase.Real.serveD (kem G) y.1 y.2.1 y.2.2 c σ).2
    σ'.mem = σ.mem ∧ (σ.exposed ⊆ σ.corrupt → σ'.exposed ⊆ σ'.corrupt) := by
  cases c with
  | act a => exact step_act (host y) σ h
  | _ => exact ⟨rfl, id⟩
theorem moved_exposed {g : Ghost G} {cert c} (h : g.σ.exposed ⊆ g.σ.corrupt) :
    (moved T Nm vk y g cert c).σ.exposed ⊆ (moved T Nm vk y g cert c).σ.corrupt := by
  cases c with
  | game c =>
    simp only [moved]
    split
    · exact h
    · exact (game_keeps c g.σ ‹_›).2 h
  | round j b =>
    simp only [moved]
    split
    iterate 3 exact h
    exact h.trans (step_round (host y) (unfiltered g.σ) j _).1.ge
  | fix k b =>
    simp only [moved]
    split <;> exact h
  | _ => exact h
theorem exposed_corrupt (cs) : (gAfter T Nm vk y cs).σ.exposed ⊆ (gAfter T Nm vk y cs).σ.corrupt := by
  induction cs with
  | nil => exact empty_subset _
  | cons c cs ih => exact moved_exposed ih
/-- A call that is no round of j leaves j's member and trail. -/
theorem moved_other {g : Ghost G} {cert c j} (h : ∀ b, c ≠ .round j b) :
    (moved T Nm vk y g cert c).σ.mem j = g.σ.mem j ∧ (moved T Nm vk y g cert c).trail j = g.trail j := by
  cases c with
  | game c =>
    simp only [moved]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨congrFun (game_keeps c g.σ ‹_›).1 j, rfl⟩
  | round l b =>
    have ne : j ≠ l := fun e => h b (e ▸ rfl)
    simp only [moved]
    split
    iterate 3 exact ⟨rfl, rfl⟩
    exact ⟨(step_round (host y) (unfiltered g.σ) l _).2.1 j ne, Function.update_of_ne ne _ _⟩
  | fix k b =>
    simp only [moved]
    split <;> simp
  | _ => exact ⟨rfl, rfl⟩
theorem moved_round {g : Ghost G} {cert j} {b : Slice U8} :
    let g' := moved T Nm vk y g cert (.round j b)
    match outcome T Nm vk j (Rust.nats b.val) y g with
    | .moves m' _ => g'.σ.mem j = m' ∧
        g'.trail j = BatchTop.trailTo T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y m'
    | _ => g'.σ.mem j = g.σ.mem j ∧ g'.trail j = g.trail j := by
  intro g'
  simp only [g', moved]
  generalize e : outcome T Nm vk j (Rust.nats b.val) y g = u
  cases u with
  | moves m' o =>
    let S : Setting G := ⟨T, Nm, vk, y, g, j, Rust.nats b.val, 0, carryOf G vk j⟩
    obtain ⟨live, -, k⟩ := Setting.outcome_moves (S := S) e
    exact ⟨(step_round (host y) (unfiltered g.σ) j _).2.2 m' o ((Setting.out_open (S := S) live).trans k),
      Function.update_self ..⟩
  | _ => exact ⟨rfl, rfl⟩
theorem small_fits (ok : Ok G) {n : ℕ} (h : n ≤ 3329) : n ≤ Usize.max := (h.trans (by norm_num)).trans ok.1
theorem carry_keys (ok : Ok G) (j : F) : Log.KeysOk (carryOf G vk j).keys ∧
    (Keyed G vk → ∀ l ∈ numbers (committee st \ G.first), l ∈ words (carryOf G vk j).keys.parties) := by
  unfold carryOf ringOf
  dsimp only
  generalize hl : present (rising (committee st \ G.first)) _ = l
  have h : l.length ≤ Usize.max := small_fits ok ((hl ▸ SessionTop.Proof.Machine.present_length ..).trans (by
    rw [Session.Proof.rising_length]; exact Batch.Proof.card_small _))
  have e1 := SessionTop.Proof.Machine.vec_val (l := l.map (word ·.1)) (by rwa [List.length_map])
  have e2 := SessionTop.Proof.Machine.vec_val (l := l.map (·.2)) (by rwa [List.length_map])
  refine ⟨⟨?_, fun k hk => ?_⟩, fun hk a ha => ?_⟩
  · show (vec _).val.length = (vec _).val.length
    rw [e1, e2, List.length_map, List.length_map]
  · rw [show _ = _ from e2] at hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    rw [← hl] at ha
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.1 (Session.Proof.mem_present.1 ha).2
    exact ok.2.2.2.2.1.2.2.2.2.2 u _ hu
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨u, h1, -, h2⟩ := hk i (Session.Proof.mem_rising.1 hi)
    obtain ⟨k, h2⟩ := Option.isSome_iff_exists.1 h2
    rw [words, e1, Rust.nats, List.map_map]
    refine List.mem_map.2 ⟨(i, k), ?_, Refine.Seed.Proof.Games.word_val i⟩
    rw [← hl]
    exact Session.Proof.mem_present.2 ⟨hi, by rw [Option.mem_def.1 h1]; exact h2⟩
/-- A carry for each batch and set of parties left out, with the keys of the first. -/
theorem carry_exists (ok : Ok G) (j : F) (b : Fin (st.f.val + 2)) {X : Finset F} (hX : X ⊆ committee st) :
    ∃ c : session.Carry, (start st c).batch = b ∧ (start st c).out = X ∧ c.keys = (carryOf G vk j).keys ∧
      (b.val ≤ st.f.val → #X ≤ st.f.val → j ∈ committee st \ X → G.first ⊆ X → Keyed G vk →
        Admits st (ground G) (proc G j) c) := by
  have hn := ok.2.1.2.1
  have hf : st.f.val ≤ 42 := by have := ok.2.1.2.2.1; omega
  have hb := b.isLt
  obtain ⟨u, hu⟩ : ∃ u : Usize, u.val = b.val + 1 :=
    ⟨Usize.ofNatCore (b.val + 1) (Nat.lt_of_lt_of_le (by omega : _ < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]))), by simp⟩
  have e := SessionTop.Proof.Machine.vec_val (l := (rising X).map word) (small_fits ok (by
    rw [List.length_map, Session.Proof.rising_length]; exact Batch.Proof.card_small _))
  have eo : pts (vec ((rising X).map word)).val = X := by
    ext l
    simp [e, pts, pt, Refine.Seed.Proof.Games.fv_word, Session.Proof.mem_rising]
  have inj : Function.Injective word := fun a a' k => by
    rw [← Refine.Seed.Proof.Games.fv_word a, k, Refine.Seed.Proof.Games.fv_word]
  refine ⟨{ carryOf G vk j with batch := u, faulty := vec ((rising X).map word) }, ?_, eo, rfl, fun h1 h2 h3 h4 h5 => ?_⟩
  · show Fin.ofNat _ (u.val - 1) = b
    rw [hu]; exact Fin.ext (by simp [Nat.mod_eq_of_lt hb])
  have hj := (Batch.Proof.mem_committee' hn).1 (mem_sdiff.1 h3).1
  refine ⟨by show 1 ≤ u.val; omega, by show u.val ≤ _; omega, ?_, ?_, fun a ha => ?_, hj.1, hj.2, fun k => ?_, rfl,
    fun l hl => (carry_keys ok j).2 h5 l ?_, ok.2.2.1⟩
  · show (vec _).val.Nodup
    rw [e]; exact (Session.Proof.rising_rises X).nodup.map inj
  · show (vec _).val.length ≤ _
    rw [e, List.length_map, Session.Proof.rising_length]; exact h2
  · change a ∈ (vec _).val at ha
    rw [e] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [Refine.Seed.Proof.Games.word_val]
    exact (Batch.Proof.mem_committee' hn).1 (hX (Session.Proof.mem_rising.1 hi))
  · change j.val ∈ Rust.nats (vec _).val at k
    rw [e, Rust.nats, List.map_map] at k
    obtain ⟨i, hi, k⟩ := List.mem_map.1 k
    have : i = j := ZMod.val_injective _ ((Refine.Seed.Proof.Games.word_val i).symm.trans k)
    exact (mem_sdiff.1 h3).2 (this ▸ Session.Proof.mem_rising.1 hi)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have hi := mem_sdiff.1 (Session.Proof.mem_rising.1 hi)
    refine List.mem_map.2 ⟨i, Session.Proof.mem_rising.2 (mem_sdiff.2 ⟨hi.1, fun k => hi.2 ?_⟩), rfl⟩
    show i ∈ pts (vec _).val
    rw [eo]; exact h4 k
end Ghost

/-! ## The collisions of Refine.Seed.Batch read the carry's keys alone, and no draw of a signing key -/
section Escapes
variable {H : Calls} {γ : Ground} {π : Process} {c c' : session.Carry} {d : Member F (types st)} {t : Trail} {b : List ℕ}
theorem postOf_keys (h : c.keys = c'.keys) : postOf H st π d c = postOf H st π d c' := by
  funext b k s l; unfold postOf; rw [h]
theorem inboxAt_keys (h : c.keys = c'.keys) : Batch.inboxAt H st π d c = Batch.inboxAt H st π d c' := by
  funext t b k; unfold Batch.inboxAt; rw [postOf_keys h]
theorem contexts_keys (h : c.keys = c'.keys) : Batch.contexts H st γ π d c = Batch.contexts H st γ π d c' := by
  funext t b s; unfold Batch.contexts; rw [inboxAt_keys h]
theorem escapes_keys (h : c.keys = c'.keys) : Clashes H st γ π d c t b = Clashes H st γ π d c' t b ∧
    Repeats H st γ π d c t b = Repeats H st γ π d c' t b ∧ Mimics H st γ π d c t b = Mimics H st γ π d c' t b := by
  unfold Clashes Repeats Mimics Batch.trailTo Batch.inboxOf
  rw [postOf_keys h, inboxAt_keys h, contexts_keys h]
  exact ⟨rfl, rfl, rfl⟩
/-- The calls with other draws of keys. -/
def redraw (H : Calls) (D : Key → ℕ → Dig → ℕ → ℕ → Key) : Calls := { H with S := { H.S with drawKey := D } }
theorem escapes_redraw {D} (h : ∀ s i u l, D s i u 1 l = H.S.drawKey s i u 1 l) :
    Clashes (redraw H D) st γ π d c t b = Clashes H st γ π d c t b ∧
    Repeats (redraw H D) st γ π d c t b = Repeats H st γ π d c t b ∧
    Mimics (redraw H D) st γ π d c t b = Mimics H st γ π d c t b := by
  have e : tables (redraw H D) st = tables H st := by
    unfold tables
    congr 1
    funext r i s l
    exact h ..
  refine ⟨rfl, rfl, ?_⟩
  unfold Mimics
  rw [e]
  rfl
end Escapes

namespace Setting
variable {S : Setting G}
theorem escapes_are (h : S.c.keys = (carryOf G S.vk S.j).keys) :
    let H := callsAt S.T S.Nm S.vk S.j S.b S.y S.g 0
    Clashes S.H st (ground G) S.π S.d S.c S.t S.b = Clashes H st (ground G) S.π S.d (carryOf G S.vk S.j) S.t S.b ∧
    Repeats S.H st (ground G) S.π S.d S.c S.t S.b = Repeats H st (ground G) S.π S.d (carryOf G S.vk S.j) S.t S.b ∧
    Mimics S.H st (ground G) S.π S.d S.c S.t S.b = Mimics H st (ground G) S.π S.d (carryOf G S.vk S.j) S.t S.b := by
  intro H
  have e : S.H = redraw H S.H.S.drawKey := rfl
  obtain ⟨a1, a2, a3⟩ := escapes_keys (H := S.H) (γ := ground G) (π := S.π) (d := S.d) (t := S.t) (b := S.b) h
  obtain ⟨b1, b2, b3⟩ := escapes_redraw (H := H) (D := S.H.S.drawKey) (γ := ground G) (π := S.π) (d := S.d) (t := S.t)
    (b := S.b) (c := carryOf G S.vk S.j) fun _ _ _ _ => rfl
  exact ⟨a1.trans (e ▸ b1), a2.trans (e ▸ b2), a3.trans (e ▸ b3)⟩
theorem apart_of (h : ¬ Meets S.T S.Nm S.vk S.j S.b S.y S.g) : S.Apart := by
  refine ⟨not_not.1 fun a => h (.inl a), fun s l x hx z e k => ?_, fun m' o l z e e' k => ?_, fun hl l r z e k => ?_,
    fun p hp p' hp' e => not_not.1 fun k => h (.inr (.inr (.inr (.inr (.inr (.inl ⟨p, hp, p', hp', k, e⟩))))))⟩
  · exact h (.inr (.inr (.inr (.inr (.inl ⟨z, k, .inl ⟨s, l, x, hx, e⟩⟩)))))
  · exact h (.inr (.inr (.inr (.inr (.inl ⟨z, k, .inr (.inl ⟨m', o, l, e, e'⟩)⟩)))))
  · exact h (.inr (.inr (.inr (.inr (.inl ⟨z, k, .inr (.inr ⟨hl, l, r, e⟩)⟩)))))
/-- In a round that meets nothing and forges nothing, all is calm. -/
theorem calm_of (f : S.Fine) (h : ¬ Meets S.T S.Nm S.vk S.j S.b S.y S.g) (hj : S.j ∉ S.g.σ.exposed)
    (hs : ∀ o ∈ passed S.T S.Nm S.vk S.g.known S.m S.t S.j S.b S.y, o.1.1 ∉ S.g.σ.exposed → (o.1, o.2.1) ∈ S.g.signed) :
    S.Calm := by
  obtain ⟨a1, a2, a3⟩ := escapes_are f.keys
  refine ⟨apart_of h, fun k => h (.inr (.inl (a1 ▸ k))), fun k => h (.inr (.inr (.inl (a2 ▸ k)))),
    fun hl k => h (.inr (.inr (.inr (.inl ⟨hl, a3 ▸ k⟩)))), fun hl x hx hn => ?_,
    fun hl l x hx k => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hl, l, .inl ⟨x, hx, k⟩⟩)))))))),
    fun hl l x hx k => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hl, l, .inr ⟨x, hx, k⟩⟩))))))))⟩
  by_contra sp
  have kept : ((host S.y).filtered S.g.σ S.i).1 .spread S.j = S.i.1 .spread S.j := not_not.1 fun k =>
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨S.j, hj, ⟨.spread, .inl k⟩,
      fun o ho e => hs o ho (by rw [e]; exact hj)⟩))))))))
  have ei : S.i.1 .spread S.j = some (S.K .spread, gotUp S.h S.T S.g.known S.m S.j .spread S.j x) :=
    congrArg (Option.map _) (Option.mem_def.1 hx)
  have cnt : (host S.y).Counts S.g.σ (S.K .spread) .spread S.j (gotUp S.h S.T S.g.known S.m S.j .spread S.j x).1 := by
    have := kept.trans ei
    unfold Host.filtered at this
    dsimp only at this
    rw [ei] at this
    exact of_decide_eq_true (Option.filter_eq_some_iff.1 this).2
  have lg := cnt.2.2.resolve_left hj
  rw [Twins.gotUp_fst, Batch.Proof.spread_fst hn] at lg
  refine h (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hl, x, hx, _, _, lg, ?_⟩)))))))
  obtain ⟨ρ, e⟩ := S.H_eq
  rw [digestsOf_same (H' := reading S.h S.T S.g.known S.m) ((part_nil e).trans Twins.part_nil.symm)] at sp
  have z : ∀ l ∈ committee st, l ≠ 0 := fun l hl k => by
    have := ((Batch.Proof.mem_committee' f.ok.2.1.2.1).1 hl).1
    rw [k] at this; cases this
  refine ((if_neg (not_not.2 (j_party f))).trans (if_pos ⟨rfl, ?_⟩)).symm
  by_cases hb : x.body = []
  · simp only [hb, true_and, not_forall, not_not] at sp
    obtain ⟨l, hl, k⟩ := sp
    exact .inr ⟨l, hl, (if_neg fun a => z l hl a.1).trans (congrArg Sum.inl k)⟩
  · exact .inl ((congrArg Sum.isRight (if_pos ⟨rfl, hb⟩)).trans rfl)
end Setting

end Refine.Seed.BatchTop.Proof.Machine
