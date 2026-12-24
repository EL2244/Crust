import Refine.GyreHelpedBatch.Witness.HashedShown
import Refine.GyreHelpedBatch.Witness.PlayNice
import Refine.GyreHelpedBatch.Witness.Engine
import Refine.GyreHelpedBatch.Main.Honest
/-! # One helper of the crate, from its start to a hand-off -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg KeyDone DrawsKey Off relayKey Fix)
open Refine.GyreHelped.Witness (Can)
open Refine.GyreHelpedBatch.Play.Witness (calm calm_ok calm_off cooked nothing tables_support)
open Refine.GyreHelpedBatch.Play.Witness (Nice nice_skel)
variable {c : Scene} {key : Keys c} {g : (z : Point) → z.V} {ω : Table c.p lock} {st : State c} {O : Oracles} {e : Entry c} {A : Mat}
  {y : Helper c.g} {b : Bytes}

theorem nice_run {κ : ℕ} {S γ : Type} {K : Plan κ S γ} {m P} (h : Nice K m P) (V : List (Engine.Input κ))
    (hV : ∀ ps, .sealed ps ∉ V) : ∃ m P, Nice (K.run V) m P := by
  induction V generalizing K m P with
  | nil => exact ⟨m, P, h⟩
  | cons i V ih =>
    have stop : ∃ m P, Nice ((Plan.stop : Plan κ S γ).run V) m P := ⟨0, 0, by rw [Shape.run_stop]; trivial⟩
    replace ih {K : Plan κ S γ} {m P} (h : Nice K m P) := ih h fun ps n => hV ps (List.mem_cons_of_mem _ n)
    show ∃ m P, Nice ((K.after i).run V) m P
    cases K <;> cases i <;> first
      | exact stop
      | exact absurd List.mem_cons_self (hV _)
      | exact ih h.2.2.2.2
      | exact ih h.2
      | exact ih h
      | exact ih (h.2 _)
      | (simp only [Plan.after]; split_ifs <;> first | exact stop | exact ih (h.2.2 _ (by assumption)) | exact ih (h.2.2 _))
theorem node_small (ht : e.t.val = 1) (y : Helper c.g) (hV : ∀ ps, .sealed ps ∉ y.view) : match y.node O (e.part key A) with
    | .deal r s _ => r ≤ 2 ^ 20 ∧ s ≤ 2 ^ 20
    | .show v _ => v.length ≤ 2 ^ 20
    | .list v _ => v.length ≤ 64
    | _ => True := by
  obtain ⟨m, P, h⟩ := nice_run (show Nice (skel c e.t) 0 0 by rw [ht]; exact nice_skel c) y.view hV
  rw [← node_skel (key := key) O e A y] at h
  generalize y.node O (e.part key A) = K at h
  cases K <;> first | trivial | exact ⟨h.2.2.1, h.2.2.2.1⟩ | simpa using h.2.1
/-- The last dealing is small, and no sealed list was read. -/
def Sized (y : Helper c.g) : Prop := (y.counts.getLastD ⟨0, 0⟩).random ≤ 2 ^ 20 ∧ (y.counts.getLastD ⟨0, 0⟩).cover ≤ 2 ^ 20 ∧ ∀ ps, .sealed ps ∉ y.view
theorem Sized.more (s : Sized y) {y' : Helper c.g} (h : y'.counts = y.counts) (l) (v : y'.view = y.view ++ l) (n : ∀ ps, .sealed ps ∉ l := by simp) : Sized y' :=
  ⟨h ▸ s.1, h ▸ s.2.1, fun ps m => (List.mem_append.1 (v ▸ m)).elim (s.2.2 ps) (n ps)⟩
theorem valid_g (c : Scene) : Valid c.g := ⟨c.ok.1, c.valid.2.2.1⟩
variable [Wide]
theorem delivery_small {n : Fin c.M → ℕ} (hn : ∀ a, n a ≤ 2 ^ 21) {x} (h : readDelivery n b = some x) : GyreHelped.Small b := by
  obtain ⟨⟨⟨v, t⟩, hx⟩, h, -⟩ := Option.map_eq_some_iff.1 h
  rw [← read_some h]
  have := GyreHelpedBatch.Witness.flatten_le (n := 2 ^ 23) (fun a => wire (v a) ++ t a) fun a => by
    have := hx a; have := hn a; rw [List.length_append, wire_length]; dsimp only at *; omega
  have : c.M * 2 ^ 23 ≤ 128 * 2 ^ 23 := Nat.mul_le_mul_right _ c.valid.2.2.1.2
  unfold GyreHelped.Small routed; dsimp only; omega
theorem hear_small (ht : e.t.val = 1) (s : Sized y) {y'} (h : y.hear O (e.part key A) b = .ok y') : GyreHelped.Small b ∧ Sized y' := by
  have due (i : Fin c.M) : sentCount (g := c.g) (y.counts.getLastD ⟨0, 0⟩) i (e.part key A).me ≤ 2 ^ 21 := by
    have := dealings_le (valid_g c) (y.counts.getLastD ⟨0, 0⟩).random
    have := dealings_le (valid_g c) (y.counts.getLastD ⟨0, 0⟩).cover
    have := s.1; have := s.2.1
    rw [sentCount_eq]; split_ifs <;> omega
  have sm := node_small (O := O) (key := key) (A := A) ht y s.2.2
  have M := c.valid.2.2.1.2
  have hk : c.k ≤ 128 := by have := c.valid.2.1; omega
  unfold Helper.hear at h
  dsimp only at h
  split at h <;> rename_i hn
  · split at h <;> cases h; exact ⟨delivery_small due (by assumption), s.more rfl _ rfl⟩
  · split at h
    · split_ifs at h <;> cases h; exact ⟨delivery_small due (by assumption), s.more rfl _ rfl⟩
    · cases h
  · split at h
    · split_ifs at h <;> cases h; exact ⟨delivery_small (n := 0) (fun _ => Nat.zero_le _) (by assumption), s.more rfl _ rfl⟩
    · cases h
  · rw [hn] at sm
    split at h <;> cases h
    rename_i o ho
    obtain ⟨⟨u, hu⟩, h, -⟩ := Option.map_eq_some_iff.1 ho
    refine ⟨?_, s.more rfl _ rfl⟩
    rw [← read_some h, GyreHelped.Small, wire_length, List.length_flatMap]
    have : (u.map fun a => (ofFn a).length).sum ≤ u.length * 128 := by
      simpa using List.sum_le_card_nsmul (u.map fun a => (ofFn a).length) 128 fun x hx => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact List.length_ofFn.trans_le hk
    dsimp only at sm this ⊢; omega
  · rw [hn] at sm
    split at h
    · split_ifs at h <;> cases h
      rename_i L ho _ _
      obtain ⟨⟨u, hu⟩, h, -⟩ := Option.map_eq_some_iff.1 ho
      refine ⟨?_, s.more rfl _ rfl⟩
      have := GyreHelpedBatch.Witness.flatten_le (n := 256) (fun a => wire (u a)) fun a => by rw [wire_length, hu a]; dsimp only at sm; omega
      have : c.g.M * 256 ≤ 128 * 256 := Nat.mul_le_mul_right _ M
      rw [← read_some h, GyreHelped.Small, List.length_append, le_length]; dsimp only; omega
    · cases h
  · cases h
theorem speak_sized (ht : e.t.val = 1) (s : Sized y) {x} (h : y.speak O (e.part key A) = .ok x) : Sized x.2 := by
  have sm := node_small (O := O) (key := key) (A := A) ht y s.2.2
  unfold Helper.speak at h
  split at h <;> rename_i hn
  · rw [hn] at sm
    split_ifs at h; cases h
    exact ⟨by simpa using sm.1, by simpa using sm.2, fun ps m => (List.mem_append.1 m).elim (s.2.2 ps) (by simp)⟩
  all_goals cases h <;> exact s
/-- An answered round has a message under `2^32` bytes. -/
theorem round_small (ht : e.t.val = 1) (s : Sized y) (live : y.stage ≠ .passed) (h : (y.round O (e.part key A) b).2.stage ≠ .failed) :
    GyreHelped.Small b ∧ Sized (y.round O (e.part key A) b).2 ∧ (y.round O (e.part key A) b).1.isOk := by
  have M := c.valid.2.2.1.2
  unfold Helper.round at h ⊢
  dsimp only at h ⊢
  split at h <;> rename_i hs
  · split_ifs at h ⊢ with eb
    · exact ⟨by rw [eb]; show (ofFn e.given.2).length < _; rw [List.length_ofFn]; decide, s, rfl⟩
    · exact absurd rfl h
  · split_ifs at h ⊢ with e1 e2
    · exact absurd rfl h
    · exact absurd rfl h
    · generalize hx : Helper.speak _ _ _ = x at h ⊢
      cases x with
      | error _ => exact absurd rfl h
      | ok x => exact ⟨by rw [GyreHelped.Small, not_not.1 e1]; show 64 * c.M < _; omega, speak_sized ht (y := { y with stage := .running, rid := _, dg := _ }) s hx, rfl⟩
  · cases e1 : y.hear O (e.part key A) b with
    | error _ => rw [e1] at h; exact absurd rfl h
    | ok y₁ =>
      obtain ⟨sm, cs⟩ := hear_small ht s e1
      rw [e1] at h
      simp only [Except.bind] at h ⊢
      generalize hx : Helper.speak _ _ _ = x at h ⊢
      cases x with
      | error _ => exact absurd rfl h
      | ok x => exact ⟨sm, speak_sized ht (by unfold Helper.toss; split; exacts [cs.more rfl _ rfl, cs]) hx, rfl⟩
  · exact absurd hs live
  · exact absurd hs h
theorem failed_stays {w : Part c.g (Fin e.t → Circuit.Out c.k Fq)} (h : y.stage = .failed) (bs : List Bytes) :
    bs.foldl (fun y b => (y.round O w b).2) y = y := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, show (y.round O w b).2 = y by rw [Helper.round, h], ih]

/-! ## The crate's helper -/
variable {o : KeyOut c.p lock slots} {K : Query c → Prop}
variable (key g e o) in
/-- The crate's helper `n` stands at `y` and has no sender yet. -/
def At (st : State c) (n : ℕ) (y : Helper c.g) : Prop := ∃ x, st.code.procs n = some x ∧ IsPublic x.pub (c.setting e.r (o.rho, o.t)) ∧
  IsHelperKey x.sk (helperOf key e.j e.r o) ∧ IsGeometry x.geo c.g ∧ x.sender = none ∧
  Inv (oraclesOf g) (e.part key (GyreHelped.expand o.rho)) (@program (calls (oraclesOf g))) (Left e.r e.t) x.helper y
/-- Only helper `n` has changed. -/
def Near (n : ℕ) (st st' : State c) : Prop := ∃ x, st' = { st with code := { st.code with procs := update st.code.procs n x } }
omit [Wide] in
theorem Near.trans {n} {s₁ s₂ : State c} (h : Near n st s₁) (h' : Near n s₁ s₂) : Near n st s₂ := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨x', rfl⟩ := h'
  exact ⟨x', by simp⟩
theorem rounds (hK : ∀ n b, K (code (.round n b))) (ht : e.t.val = 1) {n} (bs : List Bytes) (h : At key g e o st n y) (s : Sized y)
    (fin : (bs.foldl (fun y b => (y.round (oraclesOf g) (e.part key (GyreHelped.expand o.rho)) b).2) y).stage = .passed) :
    Reaches key g ω K st fun s => Near n st s ∧ ∃ y', y'.stage = .passed ∧ At key g e o s n y' := by
  induction bs generalizing y st with
  | nil => exact .here ⟨⟨st.code.procs n, by simp⟩, y, fin, h⟩
  | cons b bs ih =>
    by_cases done : y.stage = .passed
    · exact .here ⟨⟨st.code.procs n, by simp⟩, y, done, h⟩
    rw [List.foldl_cons] at fin
    obtain ⟨sm, s', ok'⟩ := round_small ht s done fun f => by rw [failed_stays f, f] at fin; cases fin
    obtain ⟨x, e0, h1, h2, h3, h4, inv⟩ := h
    obtain ⟨u, e1, rfl, e3⟩ := slice?_small sm
    obtain ⟨⟨v, z⟩, e4, r1, r2⟩ := WP.spec_imp_exists (@round_spec _ (calls (oraclesOf g)) _ (draws_calls _) _ _ _ _ _ _ _ _ _
      (packs inferInstance).2.1 deals checks h3 inv u e3)
    have e5 : @act c key (calls (oraclesOf g)) ω st.record .plain (.round n (bytes u.val)) st.code =
        ok (some (sent (bytes ·.val) v), { st.code with procs := update st.code.procs n (some { x with helper := z }) }) := by
      simp only [act, e0, e1, need, bind_tc_ok]; erw [e4]; simp
    have e6 : host key g ω (code (.round n (bytes u.val))) st = pure (sent (bytes ·.val) v,
        { st with code := { st.code with procs := update st.code.procs n (some { x with helper := z }) } }) := by
      unfold code; rw [host, e0, ofParty, if_neg (not_not.2 sm), if_pos trivial, perform_ok e5]; rfl
    refine .cons (hK n _) e6 (by
      show (sent _ v).isOk = true; rw [sent_eq r1]; exact ok') ((ih ⟨{ x with helper := z }, update_self .., h1, h2, h3, h4, r2⟩ s' fin).trans fun s ⟨a, b⟩ =>
        .here ⟨Near.trans ⟨_, rfl⟩ a, b⟩)
theorem made_sender {x : Node} (h1 : IsPublic x.pub (c.setting e.r (o.rho, o.t))) (h2 : IsHelperKey x.sk (helperOf key e.j e.r o)) (hz : x.sender = none)
    (inv : Inv O (e.part key (GyreHelped.expand o.rho)) (@program (calls O)) (Left e.r e.t) x.helper y) (hs : y.stage = .passed) :
    ∃ z, ∃ G : List (GyreHelped.Ready c.k), @Node.sends (calls O) x = ok (some z) ∧ G.length = e.t.val ∧ IsSender z (P := c.setting e.r (o.rho, o.t))
      ⟨helperOf key e.j e.r o, bytes x.helper.rid.val, G.map (·, false), (c.setting e.r (o.rho, o.t)).kid⟩ := by
  letI := calls O
  have st := inv.ends.1.2 hs
  obtain ⟨⟨k1, k2⟩, f⟩ := inv.facts
  rw [st] at f
  obtain ⟨-, nm, a, ya, na⟩ := f
  obtain ⟨l, el, hl⟩ := readies ya
  have len : l.length = e.t.val := by simpa using hl.length_eq
  have big : l.length ≤ Usize.max := by have := e.t.2; have := c.caps.2; have := usize_big; dsimp only [Scene.p] at *; omega
  have rd : List.Forall₂ IsReady l (ofFn fun g => readyOf (a g)) := by
    rw [show (ofFn fun g => readyOf (a g)) = (ofFn a).map readyOf by rw [List.map_ofFn]; rfl, List.forall₂_map_right_iff]
    exact hl.imp fun _ _ h => h.1
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((@sends _ (calls O).toExt O _ _ (plays_ext O) h1).1 x.sk _ x.helper.kid x.helper.rid
    x.helper.shape (.from l big) h2)
  have pre : ((bytes x.helper.kid.val = (c.setting e.r (o.rho, o.t)).kid ∧ nats x.helper.shape.val = [c.M, c.h, c.k]) ∧
      ∀ g ∈ l, g.kid = x.helper.kid) := ⟨⟨k1, k2⟩, fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact Aeneas.Std.Array.ext _ _ (bytes_injective (((List.forall₂_iff_get.1 hl).2 i hi (hl.length_eq ▸ hi)).2.trans k1.symm))⟩
  rw [show l = (alloc.vec.Vec.from l big).val from (alloc.vec.Vec.from_val _ _).symm] at pre rd
  cases r with
  | none => exact absurd ⟨pre, _, rd⟩ hr
  | some z =>
    obtain ⟨-, G, hG, -, hz'⟩ := hr
    refine ⟨z, G, ?_, hG.length_eq.symm.trans (by rw [alloc.vec.Vec.from_val]; exact len), hz'⟩
    obtain ⟨back, e1⟩ : ∃ back, x.helper.program_mut (@program (calls O)) = ok (some x.helper.program, back) := by
      unfold engine.Helper.program_mut
      rw [step_passed, bind_tc_ok, if_pos (by simp [st])]
      exact ⟨_, rfl⟩
    unfold Node.sends
    rw [hz]
    dsimp only
    rw [e1, bind_tc_ok]
    show (List.mapM _ x.helper.program.parts.val >>= vecOf) >>= _ = _
    rw [el, bind_tc_ok, vecOf, dif_pos big, bind_tc_ok]
    simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok, er, need]
theorem hands (hK : ∀ n b, K (code (.handOff n b))) (ht : e.t.val = 1) {n} (h : At key g e o st n y) (hs : y.stage = .passed) {ν : ℕ → Bytes}
    (hν : ∀ p, (ν p).length = 64) : Reaches key g ω K st fun s => Near n st s ∧
      ∃ x, s.code.procs n = some x ∧ x.sk.me.val = e.j ∧ x.helper.step = .Passed ∧ ∃ z ∈ x.sender, z.spent.val = [true] := by
  obtain ⟨x, e0, h1, h2, -, h4, inv⟩ := h
  obtain ⟨z, G, e1, len, hz⟩ := made_sender h1 h2 h4 inv hs
  obtain ⟨fits, rules, -, hA, sm⟩ := wanted_facts (c := c) (r := e.r) (pk := (o.rho, o.t)) hν
  have sb : GyreHelped.Small (wanted (c := c) ν).bytes := sm.trans (by decide)
  obtain ⟨u, e2, eu, su⟩ := slice?_small sb
  obtain ⟨⟨v, z'⟩, e3, r1, r2⟩ := WP.spec_imp_exists (((@sends _ (calls (oraclesOf g)).toExt _ _ _ (plays_ext _) h1).2.2 z _ hz).2 u su)
  obtain ⟨G₀, rfl⟩ := List.length_eq_one_iff.1 (len.trans ht)
  have mem : e.j ∈ (wanted (c := c) ν).A (c.setting e.r (o.rho, o.t)) := by
    obtain ⟨a, ha, ea⟩ := List.mem_map.1 (hA ▸ List.mem_range.2 e.j.2 : e.j.val ∈ _)
    exact Fin.ext ea ▸ ha
  rw [eu, Sender.handOff, if_neg (fun n => n rfl), Hand.readRequest_bytes fits] at r1 r2
  dsimp only at r1 r2
  rw [if_pos ⟨rules, mem, fun m hm => by rw [List.mem_singleton.1 hm]; exact ⟨G₀, rfl⟩⟩] at r1 r2
  obtain ⟨m, rfl⟩ : ∃ m, v = .Ok m := by cases v with | Ok m => exact ⟨m, rfl⟩ | Err _ => exact r1.elim
  have e5 : @act c key (calls (oraclesOf g)) ω st.record .plain (.handOff n (wanted (c := c) ν).bytes) st.code =
      ok (some (.ok (bytes m.val)), { st.code with procs := update st.code.procs n (some { x with sender := some z' }) }) := by
    simp only [act, e0, e1, e2, need, bind_tc_ok, e3]; rfl
  have e6 : host key g ω (code (.handOff n (wanted (c := c) ν).bytes)) st = pure (.ok (bytes m.val),
      { st with code := { st.code with procs := update st.code.procs n (some { x with sender := some z' }) } }) := by
    unfold code; rw [host, e0, ofParty, if_neg (not_not.2 sb), if_pos trivial, perform_ok e5]; rfl
  refine .cons (hK n _) e6 rfl (.here ⟨⟨_, rfl⟩, { x with sender := some z' }, update_self .., h2.me, (Inv.ends (X := calls (oraclesOf g)) inv).1.2 hs, z', rfl, ?_⟩)
  rw [r2.spent]
  dsimp only
  erw [List.map_singleton]
  simp [wanted]
end Refine.GyreHelpedBatch.Play.Hashed.Witness
