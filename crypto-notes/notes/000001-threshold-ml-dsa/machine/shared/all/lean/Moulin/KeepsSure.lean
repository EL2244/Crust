import Moulin.LosesSure
import Moulin.End
import Moulin.JReal
/-! Control: the plays that echo loses start on empty secret stores, so the program stores no share in them and does not lose. No theorem uses it. -/
namespace Threshold.Moulin.Unsound
open Skel Skel.Dist Lang Orc Classical
open E2E (Y)

/-- The length of the secret store that a start gives. -/
def space : Cmd XQ → Nat | .start _ _ _ _ b _ _ => b | _ => 0
/-- The flag is down, no share is stored, no store holds a process, and no call has written or reported. Keys have n bytes. -/
structure Still (n : Nat) (W : Num → Com) (R : Option Spec.SP → Store → Prop) (s : World Store × List (Past Store)) : Prop where
  flag : s.1.flag = false
  files : s.1.files = []
  keys : ∀ p ek, s.1.ek p = some ek → Octs n ek ∧
    (Honest W p → ∃ x y, Octs 64 x ∧ Octs 64 y ∧ ek = (Kem.keyGen x).1 ∧ s.1.secret p = secretOf (Kem.keyGen x).2 y)
  procs : ∀ P ∈ s.1.procs, R none P.store ∧ P.store.1.head? ≠ some 5
  past : ∀ x ∈ s.2, x.wrote = [] ∧ ((stored x.seen).getD []).head? ≠ some 5
variable {n : Nat} {O : Oracle} {W : Num → Com} {code : Entry → Lang.Proc} {Rep} {w : World Store} {past : List (Past Store)}
theorem idle_run {R P k priv put} (f : w.flag = false) (h : Idle R P.store (marks O (code k.e) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins])) :
    ∃ t u b, Gives O (w.run (codeMachine code) P k priv put) (.seen t, { w with procs := put u false, begun := b }) ∧
      R none u ∧ u.1.head? ≠ some 5 ∧ ((stored t).getD []).head? ≠ some 5 := by
  have g := events_gives O (code k.e) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins]
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := h
  unfold marks at *
  generalize trace .. = t at *
  rw [stored_noLeak] at h5 h6
  rw [replies_noLeak] at h3
  refine ⟨t.map (see (codeMachine code)), _, ?b, ?g, h5, h6, ?_⟩
  case g =>
    unfold World.run
    refine (congrArg (Gives O _) ?_).mp (Gives.map g _)
    rw [f, clean h1 h4, h3]; rfl
  · rw [show stored (t.map (see (codeMachine code))) = _ from (seen_facts t).2]
    cases e : stored t with
    | none => nofun
    | some x => rw [e] at h6; exact h6
theorem still_step (hn : ∀ s, (Kem.keyGen s).1.length = n) (hW : ∀ d, (W d).Fit) (R : Refines code fits Rep) (h : Still n W (Rep W (setup W hW) (opsAt O)) (w, past)) (c : Cmd XQ) (z : space c = 0)
    {g : Threshold.Ans × World Store × List (Past Store) → Rat} (k : ∀ r, Still n W (Rep W (setup W hW) (opsAt O)) r.2 → g r = 0) :
    (under O (stepL (codeMachine code) W (w, past) c)).E g = 0 := by
  obtain rfl : _ = n := (Kem.length_ek []).symm.trans (hn [])
  have keep : ∀ {a}, Gives O (stepL (codeMachine code) W (w, past) c) (a, w, past) → (under O (stepL (codeMachine code) W (w, past) c)).E g = 0 :=
    fun e => (gives_under e g).trans (k _ h)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  cases c
  case xof p => exact keep rfl
  case make p =>
    by_cases c : Honest W p ∧ w.ek p = none
    · simp only [stepL, step, if_pos c, Prog.map, Prog.bind]
      rw [under_coin, E_congr_supp (g := fun _ => 0), E_const, Rat.mul_zero]
      intro ys s
      obtain ⟨a, b, rfl⟩ := two (iid_supp s).1
      have e : noLeak _ = _ := R.make O ([a, b].flatMap E2E.bytesOf) (by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨by simp [length_bytesOf], fun x m => (List.mem_append.1 m).elim ((st_octs_y a).2 x) ((st_octs_y b).2 x)⟩)
      refine (gives_under ((Gives.map (events_gives O (code .make) [[], [], [], [], [], [a, b].flatMap E2E.bytesOf]) _).map _) _).trans (k _ ⟨?_, h2, fun q ek x => ?_, h4, h5⟩)
      · dsimp only; rw [h1]; exact clean (by rw [e]; simp) (by rw [e]; simp [orderly])
      · dsimp only at x ⊢
        have rp := st_made (e.symm ▸ replies_noLeak _)
        rw [rp.1] at x
        rw [rp.2]
        unfold E2E.upd at x ⊢
        split at x
        · next y =>
          cases x
          rw [if_pos y]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_left' (length_bytesOf a), List.drop_left' (length_bytesOf a)]
          exact ⟨⟨hn _, Kem.ek_bytes _⟩, fun _ => ⟨_, _, st_octs_y a, st_octs_y b, rfl, rfl⟩⟩
        · next y => rw [if_neg y]; exact h3 q ek x
    · exact keep (by simp only [stepL, step, if_neg c]; rfl)
  case claim p ek =>
    refine (gives_under (by simp only [stepL, step]; rfl) g).trans (k _ ?_)
    dsimp only
    split
    · next c =>
      refine ⟨h1, h2, fun q x e => ?_, h4, h5⟩
      dsimp only at e
      unfold E2E.upd at e
      split at e
      · next y => cases e; exact ⟨⟨(List.length_map _).trans c.2.2, st_isBytes_nat _⟩, fun n => absurd (y ▸ n) c.1⟩
      · exact h3 q x e
    · exact ⟨h1, h2, h3, h4, h5⟩
  case start p e d a b inp coins =>
    obtain rfl : b = 0 := z
    cases e1 : w.ek p with
    | none => exact keep (by simp only [stepL, step, e1]; rfl)
    | some ek =>
    cases e2 : w.input W p e d inp.nat with
    | none => exact keep (by simp only [stepL, step, e1, e2]; rfl)
    | some x =>
    by_cases hp : Honest W p
    case neg => exact keep (by simp only [stepL, step, e1, e2, if_neg hp]; rfl)
    obtain rfl : e = .keygen := by cases e <;> simp [World.input, h2] at e2 ⊢
    obtain ⟨r, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨z, oz⟩ : ∃ z, Octs _ z := ⟨ek, (h3 p ek e1).1⟩
    obtain ⟨rfl, -⟩ := st_comDescr_eq z e3
    obtain ⟨s, y, o1, o2, rfl, e4⟩ := (h3 p ek e1).2 hp
    have pv := st_party_val hW hp.1
    have me : ekD w z p.1 p.2 = (Kem.keyGen s).1 := by unfold ekD; rw [e1, Option.getD_some]
    have oc : ∀ d j, Octs _ (ekD w z d j) := fun d j => by
      unfold ekD
      cases e : w.ek (d, j) with
      | none => exact oz
      | some v => exact (h3 _ v e).1
    have st := R.start W hW O _ (tied_all O) p.1 d (party p).2 .keygen s y _ _ none _ a 0 inp.nat coins.nat (pv ▸ hp.1) o1 o2 (pv ▸ me)
      (fun j _ => oc p.1 j) (fun j _ => oc d j) nofun rfl (st_isBytes_nat _) (st_isBytes_nat _)
    simp only [pv, me, ← e4] at st
    let c : Call := ⟨.keygen, d, inp.nat, (Kem.keyGen s).1 ++ p.2 :: comDescrOf W p.1 (ekD w z p.1), coins.nat⟩
    obtain ⟨t, u, bg, g1, g2, g3, -⟩ := idle_run (O := O) (code := code) (R := Rep W (setup W hW) (opsAt O)) (w := w)
      (P := ⟨p, c, [], [], .replicate a 0, .replicate 0 0⟩) (k := c) (priv := w.secret p ++ []) (put := fun s _ => w.procs ++ [⟨p, c, [], [], s⟩]) h1 (by
        split at st
        · exact st
        · rwa [if_neg fun c => by have := c.2.1.2.2.1; omega] at st)
    refine (gives_under (by simp only [stepL, step, e1, e2, if_pos hp]; exact g1.map _) g).trans (k _ ⟨h1, h2, h3, fun P m => ?_, h5⟩)
    exact (List.mem_append.1 m).elim (h4 P) fun m => List.mem_singleton.1 m ▸ ⟨g2, g3⟩
  case call i e inp msg =>
    cases e1 : w.procs[i]? with
    | none => exact keep (by simp only [stepL, step, e1, Prog.map, Prog.bind]; rfl)
    | some P =>
    have m := h4 P (List.mem_of_getElem? e1)
    simp only [stepL, step, e1]
    split
    · next c =>
      obtain ⟨t, u, bg, g1, g2, g3, g4⟩ := idle_run (O := O) (code := code) (w := w) (P := P) (k := ⟨e, 0, inp.nat, msg.nat, []⟩) (priv := []) h1
        ((R.call W hW O _ (tied_all O) e c inp.nat msg.nat P.store (st_isBytes_nat _) (st_isBytes_nat _)).1 m.1)
      refine (gives_under (g1.map _) g).trans (k _ ⟨h1, h2, h3, fun Q x => ?_, fun x y => ?_⟩)
      · rcases List.mem_or_eq_of_mem_set x with x | rfl
        · exact h4 Q x
        · first | exact ⟨g2, g3⟩ | (split <;> exact ⟨g2, g3⟩)
      · simp only [e1] at y
        rcases List.mem_append.1 y with y | y
        · obtain rfl := List.mem_singleton.1 y
          exact ⟨by simp [h2], g4⟩
        · exact h5 x y
    · refine (under_ret ..).trans (k _ ⟨h1, h2, h3, h4, fun x y => ?_⟩)
      simp only [e1] at y
      rcases List.mem_append.1 y with y | y
      · obtain rfl := List.mem_singleton.1 y
        exact ⟨by simp [h2], nofun⟩
      · exact h5 x y
  case copy i kg =>
    exact (under_ret ..).trans (k _ ⟨h1, h2, h3, fun P m => h4 P ((List.mem_append.1 m).elim id fun m =>
      List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1)), h5⟩)
  all_goals exact keep (by simp [stepL, step, World.input, h2]; rfl)
theorem still_run {α : Type} (hn : ∀ s, (Kem.keyGen s).1.length = n) (hW : ∀ d, (W d).Fit) (R : Refines code fits Rep) {fin : α × World Store × List (Past Store) → Orc Bool}
    (k : ∀ r, Still n W (Rep W (setup W hW) (opsAt O)) r.2 → Gives O (fin r) false) : ∀ (A : Prog (Cmd XQ) Threshold.Ans α) s,
    Still n W (Rep W (setup W hW) (opsAt O)) s → A.Budget space 0 → (under O ((A.via (stepL (codeMachine code) W) s).bind fin)).E ind = 0
  | .ret _, _, h, _ => gives_under (k _ h) _
  | .ask c f, s, h, b => by
    rw [Prog.via, bind_assoc', under_bind]
    exact still_step hn hW R h c (Nat.le_zero.1 b.1) fun r y => still_run hn hW R k _ _ y ((b.2 r.1).mono (Nat.sub_le ..))
  | .coin d f, s, h, b => by
    rw [Prog.via, Prog.bind, under_coin, E_congr_supp (g := fun _ => 0) fun x y => still_run hn hW R k _ _ h (b x y), E_const, Rat.mul_zero]
/-- **If all starts give a secret store of no bytes, the program does not fault, stores no share and does not lose**, with no premise on ML-KEM. -/
theorem code_refuses {α : Type} (hW : ∀ d, (W d).Fit) {A : Prog (Cmd XQ) Threshold.Ans α} (b : A.Budget space 0) :
    let G := A.via (stepL (codeMachine JCode.entry) W) (start _, [])
    ((G.map fun s => decide (s.2.1.flag = true ∨ s.2.1.files ≠ [])).run (lazy (MM.univ Y)) []).Pr (·.1) = 0 ∧
    ((G.bind fun s => lost W (codeMachine JCode.entry) s.2).run (lazy (MM.univ Y)) []).Pr (·.1) = 0 := by
  obtain ⟨Rep, R, -⟩ := refines
  obtain ⟨n, hn⟩ : ∃ n, ∀ s, (Kem.keyGen s).1.length = n := ⟨_, Kem.length_ek⟩
  have k : ∀ fin : α × World Store × List (Past Store) → Orc Bool, (∀ O r, Still n W (Rep W (setup W hW) (opsAt O)) r.2 → Gives O (fin r) false) →
      (((A.via (stepL (codeMachine JCode.entry) W) (start _, [])).bind fin).run (lazy (MM.univ Y)) []).Pr (·.1) = 0 := fun fin h =>
    (lazy_eq_of_under E2E.PF.univ_ne _ (.ret false) [] ind ind fun O _ => by
      rw [under_ret]; exact still_run hn hW R (h O) A _ ⟨rfl, rfl, nofun, nofun, nofun⟩ b).trans (by simp only [Prog.run, E_pure]; rfl)
  refine ⟨k _ fun O r h => (decide_eq_false (by simp [h.flag, h.files])).symm, k _ fun O r h => ?_⟩
  have no : ∀ x ∈ r.2.2, ∀ y pk, ¬ x.Reports (codeMachine JCode.entry) y pk := fun x m y pk z => (h.past x m).2 (by
    have := congrArg List.head? z.2.2
    rwa [List.head?_take, if_neg (by decide)] at this)
  rw [lost, if_neg (by simp [h.flag]), h.files]
  refine (decide_eq_false fun z => z.2 ⟨nofun, nofun, fun pk ⟨P, m, _, e⟩ => absurd ?_ (h.procs P m).2, fun _ _ => 0,
    fun x m y pk z => absurd z (no x m y pk), fun x m y key z => z.elim (absurd · (no x m y key)) fun ⟨_, u, _⟩ => ?_⟩).symm
  · have := congrArg List.head? e
    rwa [List.head?_take, if_neg (by decide)] at this
  · rw [(h.past x m).1] at u; cases u
/-- **The listed plays are of this kind.** -/
theorem plays_refused (d : Num) (i j : Nat) (a : Fin 256) (pk t fam pk') (x : Int) (n : List Nat) :
    ∀ l ∈ [twoKeys d i j a, twoShares d i a, noOrigin d i a, unreported d i a, otherKey d i a, splitSession d i j a, dealt a pk t fam pk',
      twice x [report 0 0, opens 0 0 .join (nm 0) [1], report 3 1], twice x [.call 0 .first [1] [], .call 1 .first [1] [], report 0 0, report 1 1]],
    (play (keys d n ++ l)).Budget space 0 := fun l m => by
  rw [play_budget, List.map_append, List.sum_append, keys_cost space 0 0 (fun _ => rfl) (fun _ _ => rfl), Nat.zero_mul]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl 0
end Threshold.Moulin.Unsound

/-- info: 'Threshold.Moulin.Unsound.code_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.code_refuses
/-- info: 'Threshold.Moulin.Unsound.plays_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Unsound.plays_refused
