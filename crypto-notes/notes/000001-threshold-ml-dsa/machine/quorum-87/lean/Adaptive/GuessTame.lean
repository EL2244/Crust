import Adaptive.GuessTold
import Adaptive.GuessParty
import Moulin.JStepG
import MoulinBinary.JoinTie
import Processor.Game
/-! No call of the code faults, whoever is corrupted. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Dist Classical Orc Lang Spec
open E2E (Y upd bytesOf Setup)
section
variable {X A α β : Type} {O : X → A}
theorem gives_supp {T : Prog X A α} {a r : α} (h : Gives O T a) (s : (under O T).Supp r) : r = a := by
  induction T with
  | ret x => obtain ⟨y, h1, rfl⟩ := supp_map s; cases supp_pure h1; exact h.symm
  | ask q k ih =>
    obtain ⟨y, h1, rfl⟩ := supp_map s
    obtain ⟨z, h2, h3⟩ := supp_bind h1
    cases supp_pure h2
    refine Classical.byContradiction fun n => ?_
    obtain ⟨w, m, p⟩ := h3
    exact n (ih _ h ⟨w * 1, List.mem_flatMap.2 ⟨_, m, List.mem_singleton.2 rfl⟩, by rw [Rat.mul_one]; exact p⟩)
  | coin d k => exact h.elim
theorem ret_supp {a r : α} (s : (under O (.ret a : Prog X A α)).Supp r) : r = a := gives_supp (T := .ret a) rfl s
theorem coin_supp {d : Dist β} {k : β → Prog X A α} {r : α} (s : (under O (.coin d k)).Supp r) : ∃ b, d.Supp b ∧ (under O (k b)).Supp r := by
  obtain ⟨y, h1, rfl⟩ := supp_map s
  obtain ⟨z, h2, w, m, p⟩ := supp_bind h1
  exact ⟨z, h2, w * 1, List.mem_flatMap.2 ⟨_, m, List.mem_singleton.2 rfl⟩, by rw [Rat.mul_one]; exact p⟩
end

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {V W : Num → Com} {R : Option SP → Store → Prop} {w : World Store} {O : Oracle}
def Held (R : Option SP → Store → Prop) (p : Id) (s : Store) : Prop := ∃ g, R g s ∧ ∀ P, g = some P → P.p = party p
/-- V is the first family, W the present one. -/
structure Sane (V : Num → Com) (R : Option SP → Store → Prop) (W : Num → Com) (w : World Store) : Prop where
  like : ∀ d, W d = { V d with bad := (W d).bad }
  hon : ∀ p, Honest W p → Honest V p
  flag : w.flag = false
  ek : ∀ p b, w.ek p = some b → Octs 1568 b
  made : ∀ p e, Honest W p → w.ek p = some e → ∃ seed hedge, Octs 64 seed ∧ Octs 64 hedge ∧ e = (Kem.keyGen seed).1 ∧
    w.secret p = secretOf (Kem.keyGen seed).2 hedge
  files : ∃ fs : List (Id × File), w.files = fs.map (fun x => (x.1, filePub V (party x.1) x.2, fileSec V (party x.1) x.2)) ∧
    ∀ x ∈ fs, FileOk V (party x.1) x.2
  procs : ∀ Q ∈ w.procs, Held R Q.who Q.store
theorem Sane.input (h : Sane V R W w) : w.input W = w.input V := by
  have r : w.comDescr W = w.comDescr V := funext fun d => by unfold World.comDescr head; rw [h.like d]
  funext p e other inp
  unfold World.input
  rw [r]
/-- The events of a call of party p on the store s. -/
structure Fine (V : Num → Com) (R : Option SP → Store → Prop) (p : Id) (s : Store) (l : Events) : Prop where
  fault : Ev.fault ∉ l
  order : orderly l
  next : Held R p ((stored l).getD s)
  reply : (∃ a, replies l = [(a, [])]) ∨ ∃ x a, FileOk V (party p) x ∧ replies l = [(filePub V (party p) x ++ a, fileSec V (party p) x)]
theorem Fine.idle {p s l} (h : Idle R s (noLeak l)) : Fine V R p s l :=
  ⟨fault_noLeak h.fault, orderly_noLeak h.order, ⟨none, stored_noLeak l ▸ h.next, nofun⟩, .inl ⟨_, replies_noLeak l ▸ h.reply⟩⟩
theorem Fine.acts {p s l e r} (h : Acts V R e s r (noLeak l)) (hp : r.2.1.p = party p) : Fine V R p s l := by
  refine ⟨fault_noLeak h.fault, orderly_noLeak h.order, ⟨_, stored_noLeak l ▸ h.next, fun P a => by cases a; exact hp⟩, ?_⟩
  have a := h.reply
  have b := h.file
  rw [replies_noLeak, hp] at a
  rw [hp] at b
  cases z : r.2.2 with
  | none => rw [z] at a; exact .inl ⟨_, a⟩
  | some x => rw [z] at a; exact .inr ⟨x, _, b x z, a⟩
theorem Sane.run (h : Sane V R W w) {P : Proc Store} {c : Call} {priv put r}
    (f : Fine V R P.who P.store (trace O (code c.e) [P.store.1, P.store.2, c.inp, c.msg, priv, c.coins]))
    (hp : ∀ s a, ∀ Q ∈ put s a, Q ∈ w.procs ∨ Q.who = P.who ∧ Q.store = s)
    (s : (under O (w.run (codeMachine code) P c priv put)).Supp r) : Sane V R W r.2 := by
  cases gives_supp ((events_gives O (code c.e) [P.store.1, P.store.2, c.inp, c.msg, priv, c.coins]).map _) s
  generalize trace O _ _ = l at f
  refine ⟨h.like, h.hon, by simp [h.flag, any_fault f.fault, f.order], h.ek, h.made, ?_, fun Q m => (hp _ _ Q m).elim (h.procs Q) fun z => ?_⟩
  · obtain ⟨fs, f1, f2⟩ := h.files
    dsimp only
    rcases f.reply with ⟨a, e⟩ | ⟨x, a, ok, e⟩
    · exact ⟨fs, by rw [e]; exact f1, f2⟩
    · have ne : fileSec V (party P.who) x ≠ [] := fun z => by have := st_length_fileSec ok; rw [z] at this; cases this
      refine ⟨(P.who, x) :: fs, by rw [e, f1]; simp [ne, List.take_left' (st_length_filePub ok)], fun y m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ok
      · exact f2 y m
  · rw [z.1, z.2]; exact f.next

variable (hR : Refines code room Rep) (hV : ∀ d, (V d).Fit)
include hR
theorem Sane.start (h : Sane V (Rep V (setup V hV) (On.opsAt O)) W w) {p e other a b ek z} {inp coins : Octets} (hon : Honest W p)
    (h1 : w.ek p = some ek) (h2 : w.input V p e other inp.nat = some z) : Fine V (Rep V (setup V hV) (On.opsAt O)) p (.replicate a 0, .replicate b 0)
      (trace O (code e) [.replicate a 0, .replicate b 0, inp.nat, ek ++ z.1, w.secret p ++ z.2, coins.nat]) := by
  obtain ⟨seed, hedge, o1, o2, rfl, sec⟩ := h.made p ek hon h1
  obtain ⟨fs, g1, g2⟩ := h.files
  obtain ⟨file, f0, f1, -⟩ := st_input_given (.replicate 1568 0) hV (h.hon p hon) g1 h2
  have pv := st_party_val hV (h.hon p hon).1
  have oc : ∀ d j, Octs 1568 (ekD w (.replicate 1568 0) d j) := fun d j => by
    unfold ekD
    cases q : w.ek (d, j) with
    | none => exact ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩
    | some e => exact h.ek _ _ q
  have me : ekD w (.replicate 1568 0) p.1 p.2 = (Kem.keyGen seed).1 := by unfold ekD; rw [h1, Option.getD_some]
  have st := hR.start V hV _ _ (On.tied_at O) p.1 other (party p).2 e _ _ _ _ file z a b inp.nat coins.nat (pv ▸ (h.hon p hon).1) o1 o2 (pv ▸ me)
    (fun j _ => oc p.1 j) (fun j _ => oc other j) (fun v q => ⟨g2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some (f1 v q).1)).1, by
      have q := List.find?_some (f1 v q).1
      exact of_decide_eq_true q⟩) f0 (st_isBytes_nat _) (st_isBytes_nat _)
  simp only [pv, me] at st
  rw [sec]
  split at st
  · exact .idle st
  · next t _ =>
    by_cases c : coins.nat.length = 72 ∧ room (setup V hV) t.1 a b ∧ ∀ j ∈ E2E.RO.keyPlaces ((setup V hV).par t.1)
        (if e = .join then E2E.newId (party p).2 else E2E.oldId (party p).2),
        keyTaken (keyAt e (ekD w (.replicate 1568 0) p.1) (ekD w (.replicate 1568 0) other) j)
    · rw [if_pos c] at st; exact .acts st rfl
    · rw [if_neg c] at st; exact .idle st
theorem Sane.step (h : Sane V (Rep V (setup V hV) (On.opsAt O)) W w) (c : Cmd XQ) (ha : ∀ p ∈ w.actor c, Honest W p) (r)
    (s : (under O (step (codeMachine code) W w c)).Supp r) : Sane V (Rep V (setup V hV) (On.opsAt O)) W r.2 := by
  have idle : (under O (.ret (Ans.seen [], w) : Prog XQ Y _)).Supp r → Sane V (Rep V (setup V hV) (On.opsAt O)) W r.2 := fun s => by
    cases ret_supp s; exact h
  cases c with
  | xof p => cases gives_supp (T := .ask p fun y => .ret (Ans.y y, w)) (a := (.y (O p), w)) rfl s; exact h
  | claim p ek =>
    cases ret_supp s
    dsimp only
    split
    · next k =>
      refine { h with ek := fun q b e => ?_, made := fun q e a y => h.made q e a ((st_upd_ne _ _ fun z : q = p => k.1 (z ▸ a)).symm.trans y) }
      dsimp only [upd] at e
      split at e
      · cases e; exact ⟨(List.length_map _).trans k.2.2, st_isBytes_nat _⟩
      · exact h.ek _ _ e
    · exact h
  | copy j kg =>
    cases ret_supp s
    refine { h with procs := fun Q m => (List.mem_append.1 m).elim (h.procs Q) fun m => ?_ }
    exact h.procs Q (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))
  | make p =>
    simp only [Moulin.step] at s
    split at s
    · obtain ⟨ys, hys, s⟩ := coin_supp s
      have co : Octs 128 (ys.flatMap bytesOf) := by
        refine ⟨?_, fun x hx => ?_⟩
        · match ys, iid_length _ _ hys with
          | [_, _], _ => simp [bytesOf]
        · obtain ⟨y, -, hx⟩ := List.mem_flatMap.1 hx
          exact Pf.bytesOf_lt y x hx
      generalize ys.flatMap bytesOf = k at s co
      have m := hR.make O k co
      cases gives_supp ((events_gives O (code .make) [[], [], [], [], [], k]).map _) s
      unfold marks at m
      generalize trace O _ _ = l at m
      have rp := replies_noLeak l
      have nf := any_fault (fault_noLeak (t := l) (by rw [m]; simp))
      have od := orderly_noLeak (t := l) (by rw [m]; simp [orderly])
      rw [m] at rp
      dsimp only
      rw [(st_made rp).1, (st_made rp).2]
      refine { h with flag := by simp [h.flag, nf, od], ek := fun q b e => ?_, made := fun q e a y => ?_ }
      · dsimp only [upd] at e
        split at e
        · cases e; exact ⟨Kem.length_ek _, Kem.ek_bytes _⟩
        · exact h.ek _ _ e
      · by_cases z : q = p
        · subst z
          exact ⟨k.take 64, k.drop 64, ⟨by rw [List.length_take, co.1]; rfl, fun x m => co.2 x (List.mem_of_mem_take m)⟩,
            ⟨by rw [List.length_drop, co.1], fun x m => co.2 x (List.mem_of_mem_drop m)⟩, Option.some.inj (y.symm.trans (st_upd_eq ..)), st_upd_eq ..⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.made q e a ((st_upd_ne _ _ z).symm.trans y)
          exact ⟨a1, a2, a3, a4, a5, (st_upd_ne _ _ z).trans a6⟩
    · exact idle s
  | start p e other a b inp coins =>
    simp only [Moulin.step, h.input] at s
    split at s
    · next ek z h1 h2 =>
      rw [if_pos (ha p rfl)] at s
      exact h.run (h.start hR hV (ha p rfl) h1 h2) (fun _ _ Q m => (List.mem_append.1 m).imp_right fun m => by
        cases List.mem_singleton.1 m; exact ⟨rfl, rfl⟩) s
    · exact idle s
  | call j e inp msg =>
    simp only [Moulin.step] at s
    split at s
    · next Q hQ =>
      split at s
      · next he =>
        obtain ⟨hI, hA⟩ := hR.call V hV _ _ (On.tied_at O) e he inp.nat msg.nat Q.store (st_isBytes_nat _) (st_isBytes_nat _)
        obtain ⟨g, g1, g2⟩ := h.procs Q (List.mem_of_getElem? hQ)
        refine h.run (c := ⟨e, 0, inp.nat, msg.nat, []⟩) ?_ (fun _ _ x m => (List.mem_or_eq_of_mem_set m).imp_right fun z => by
          rw [z]; split <;> exact ⟨rfl, rfl⟩) s
        cases g with
        | none => exact .idle (hI g1)
        | some P => exact .acts (hA P g1) ((p_call ..).trans (g2 P rfl))
      · exact idle s
    · exact idle s
  | hear p inp =>
    simp only [Moulin.step, h.input] at s
    split at s
    · next z h2 =>
      have hon := h.hon p (ha p rfl)
      obtain ⟨fs, g1, g2⟩ := h.files
      obtain ⟨file, f0, f1, f2, -⟩ := st_input_given [] hV hon g1 h2
      obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (f2.2 (.inl rfl))
      have nm := List.find?_some (f1 x rfl).1
      cases Option.some.inj f0
      obtain ⟨a1, -, -, a4⟩ := hR.hear V _ _ hV (On.tied_at O) p.1 (party p).2 x inp.nat ((st_party_val hV hon.1).symm ▸ hon.1)
        (g2 _ (List.mem_filter.1 (List.mem_of_find?_eq_some (f1 x rfl).1)).1) (of_decide_eq_true nm) (st_isBytes_nat inp)
      cases gives_supp ((events_gives O (code .hear) [[], [], inp.nat, filePub V (party p) x, fileSec V (party p) x, []]).map _) s
      have b1 := any_fault (fault_noLeak a1)
      have b2 := orderly_noLeak a4
      rw [show ((p.1.val, (party p).2) : E2E.Party) = party p from rfl] at b1 b2
      exact { h with flag := by simp [h.flag, b1, b2], files := ⟨fs, g1, g2⟩ }
    · exact idle s
omit hR in
theorem Sane.corruption (h : Sane V R W w) (p : Id) : Sane V R (corruption W p) w :=
  have k : ∀ q, Honest (Moulin.corruption W p) q → Honest W q := fun q a => ⟨a.1, fun m => a.2 (by
    unfold Moulin.corruption; dsimp only; split; exact List.mem_cons_of_mem _ m; exact m)⟩
  { h with like := fun d => by unfold Moulin.corruption; rw [h.like d], hon := fun q a => h.hon q (k q a), made := fun q e a => h.made q e (k q a) }
omit hR in
theorem Sane.shed (h : Sane V R W w) (p : Id) : Sane V R W (w.shed p) := by
  unfold World.shed; split
  · refine { h with ek := fun q b e => ?_, made := fun q b a e => ?_ } <;> dsimp only [E2E.upd] at e ⊢ <;> split at e
    · cases e
    · exact h.ek q b e
    · cases e
    · next n => rw [if_neg n]; exact h.made q b a e
  · exact h
include hV
theorem tame (O : Oracle) : ∃ I, Tame (codeMachine code) O I ∧ I V (start _) :=
  ⟨Sane V (Rep V (setup V hV) (On.opsAt O)), ⟨fun _ _ _ => told .., fun _ _ p h => h.corruption p, fun _ _ p h => h.shed p,
    fun _ _ c h => h.step hR hV c, fun _ _ h => h.flag, fun _ _ p b h => h.ek p b⟩, fun _ => rfl, fun _ a => a, rfl, nofun, nofun, ⟨[], rfl, nofun⟩, nofun⟩
/-- The flag is never set. -/
theorem never_flags {F : Type} (A : Prog (Adaptive (Cmd XQ)) (Ans ⊕ Loot Store) F) :
    chance (stepA (codeMachine code)) (V, start _, ()) (fun _ s => .ret s.2.1.flag) A = 0 := by
  refine Rat.le_antisymm (Rat.le_trans (lazy_le_of_under E2E.PF.univ_ne _ (.ret false) [] ind ind fun O _ => ?_) (by simp [Prog.run])) (E_nonneg _ fun _ => ind_nonneg _)
  obtain ⟨I, hI, h⟩ := tame hR hV O
  rw [under_ret]
  generalize start Store = w at h
  clear hV
  induction A generalizing V w with
  | ret a => simp only [Prog.via, Prog.bind, under_ret, hI.flag _ _ h]; exact Rat.le_refl
  | coin d k ih => simp only [Prog.via, Prog.bind, under_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b w h
  | ask c k ih =>
    rw [Prog.via, bind_bind, under_bind]
    cases c with
    | corrupt p => simp only [stepA, adaptive, under_ret]; split; exact ih _ _ (hI.shed _ _ p (hI.corruption _ _ p h)); exact ih _ w h
    | base c =>
      simp only [stepA, adaptive]
      split
      · next a => rw [under_map, step0, under_map]; exact E_le_const _ Rat.le_refl fun r s => ih _ _ (hI.step _ _ c h a r s)
      · rw [under_ret]; exact ih _ w h
end Threshold.Moulin.Guess
