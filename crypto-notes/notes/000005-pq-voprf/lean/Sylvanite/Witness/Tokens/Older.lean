import Sylvanite.Proof.Impl.Tokens.Older
import Sylvanite.Proof.Impl.Tokens.ClientWitness
import Sylvanite.Proof.Impl.Tokens.Lists
/-! The hypotheses of the statements in Proof/Defs/Tokens/{SameKey,Older}.lean, and of those on the schedule, can be met. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl.Wit
open Sylvanite.Tok Sylvanite.Tok.Client

/-! A token is fetched, stored, and shown by a later operation. -/

def late : List machine.Event := (events.drop 2).reverse
def fetch : List machine.Event := late ++ [.Bytes (text _ json_len), nil]
def take : List machine.Event := taking.reverse
def life : List Runs.Move := take.map .got ++ ask :: (fetch.map .got ++ [fill])

noncomputable def run (x : Next L Bytes Bytes Bytes) : List machine.Event → Next L Bytes Bytes Bytes
  | [] => x
  | ev :: l => step (cfgV cfg) (run x l).1 (run x l).2.1 (evOf (run x l).2.2 ev)

theorem run_eq (x l) : run x l = ahead cfg x l.reverse := by
  induction l with
  | nil => rfl
  | cons ev l ih => rw [run, ih, List.reverse_cons, ahead, ahead, List.foldl_append]; rfl

noncomputable def x0 : Next L Bytes Bytes Bytes :=
  ({ (run x3 late).1 with shown := true }, .takeRead (plan (cfgV cfg) 0 0 15), .readW)

theorem run_got {l x} (h : core (mobj cfg l) = x) (e : List machine.Event) :
    core (mobj cfg (e.map .got ++ l)) = run x e := by
  induction e with
  | nil => exact h
  | cons ev e ih => rw [run, ← ih]; rfl

theorem t1 : core (mobj cfg [fill]) = x1 := s1

theorem one (x a) : run x [a] = step (cfgV cfg) x.1 x.2.1 (evOf x.2.2 a) := rfl
theorem two (x a b) : run x [b, a] = ahead cfg x [a, b] := rfl

theorem run_late (l) : run x1 (l ++ [.Bytes (text _ json_len), nil]) = run x3 l := by
  induction l with
  | nil => exact (two x1 _ _).trans (s3 [])
  | cons ev l ih => rw [List.cons_append, run, ih, run]

theorem at_late (n) : core (mobj cfg ((fetch.drop n).map .got ++ [fill])) = run x3 (late.drop n) ∨ 15 < n :=
  (Nat.lt_or_ge 15 n).symm.imp_left fun h => by
    rw [run_got t1, fetch, List.drop_append_of_le_length (by simpa [late, events] using h), run_late]

theorem t0 : core (mobj cfg (ask :: (fetch.map .got ++ [fill]))) = x0 := by
  have : (run x3 late).1.shown = false := by
    rw [run_eq]; delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel
  rw [x0]
  rw [← run_late, ← fetch, ← run_got t1] at this ⊢
  generalize fetch.map Runs.Move.got ++ [fill] = l at this ⊢
  simp only [core, mobj, ask, moveOf, Obj.move] at this ⊢
  erw [asked]
  rw [this, if_neg (by decide)]

def logS (l : List Runs.Move) : (Runs.objects fun _ => cfg).Log := l.map (0, ·)

theorem moves_logS (l) : (Runs.objects fun _ => cfg).moves (logS l) 0 = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (Objects.moves_self ..).trans (congrArg _ ih)

theorem last_logS (l) : actionV ((Runs.objects fun _ => cfg).last (logS l) 0) = (mobj cfg l).act.bytes := by
  obtain ⟨o, e, r⟩ := after_rel cfg_ok l
  rw [Objects.last, moves_logS, ← r.act]
  simp only [Runs.objects, e]; rfl

def full : machine.Event → Bool | .Bytes b => b.val ≠ [] | _ => false
def reads : BAction → Bool | .read 2 => true | _ => false

def writes : BAction → Option (ℕ × Bytes) | .swap r _ n => some (r, n) | _ => none
theorem kept : writes (run x3 (late.drop 3)).2.2.bytes = some (2, purse) := by
  rw [run_eq]; delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel

theorem early {ev f} (h : ev :: f <:+ fetch) (a : full ev) : reads (run x1 f).2.2.bytes = false := by
  have k : (List.range 15).all fun j => !(late.drop j).head?.any full || !reads (run x3 (late.drop (j + 1))).2.2.bytes := by
    simp only [run_eq]; delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel
  have e := List.suffix_iff_eq_drop.1 h
  generalize fetch.length - (ev :: f).length = j at e
  have ef : f = fetch.drop (j + 1) := by rw [← List.tail_drop, ← e]; rfl
  have l : late.length = 15 := rfl
  rcases Nat.lt_or_ge j 15 with q | q
  · have := List.all_eq_true.1 k j (List.mem_range.2 q)
    rw [fetch, List.drop_append_of_le_length (by omega)] at e ef
    have hd : (late.drop j).head? = some ev := by
      have := congrArg List.head? e
      rw [List.head?_append, List.head?_drop, List.getElem?_eq_getElem (by omega)] at this
      rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]; exact this.symm
    rw [ef, run_late]; simpa [hd, a] using this
  · rw [ef, fetch, List.drop_append, List.drop_eq_nil_of_le (by omega), l, show j + 1 - 15 = j - 15 + 1 by omega]
    rcases j - 15 with _ | n
    · rw [List.drop_succ_cons, List.drop_zero, List.nil_append, one, show step _ x1.1 x1.2.1 (evOf x1.2.2 nil) = _ from step_due _ _ _ rfl]; rfl
    · simp only [List.drop_succ_cons, List.drop_nil]; rfl

theorem stored : ∃ o t x r, Runs.Stocked (fun _ => cfg) (· = 0) (logS life) ∧ Runs.ShowsNow (fun _ => cfg) (logS life) 0 o t ∧
    Runs.Finds (fun _ => cfg) (logS life) 0 x r ∧ tokenV x.token = t := by
  obtain ⟨o, eo, ro⟩ := after_rel cfg_ok life
  have eo' : Runs.after cfg ((Runs.objects fun _ => cfg).moves (logS life) 0) = some o := by rw [moves_logS]; exact eo
  obtain ⟨h, a⟩ : ∃ h, o.act = .Header h := by
    have a := ro.act
    rw [show (mobj cfg life).act = (run x0 take).2.2 from congrArg (·.2.2) (run_got t0 take)] at a
    have : code (actionV o.act) = 7 := by
      rw [a, x0, run_eq, run_eq]; delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel
    revert this; cases o.act <;> simp [code, actionV]
  obtain ⟨-, t, ext, e, wf, -, -, -, old, _, w, _, _, x, _, m, -, e2, -, e3, -, -, -, q, -⟩ :=
    rust_showOk _ _ _ (reach_after cfg_ok eo) a
  obtain ⟨r, s, la⟩ := cur_log (c := fun _ => cfg) eo' m
  refine ⟨o, t, x, r, ?_, ⟨eo', wf, h, ext, a, e⟩,
    ⟨old, w, ⟨s, la⟩, e2, by simp [e3]⟩, q⟩
  rintro i b r - ⟨s₀, la⟩
  obtain ⟨l, s, q⟩ := List.suffix_map_iff.1 s₀
  rcases l with _ | ⟨_, l⟩ <;> cases q
  clear s₀
  replace la : (Runs.objects fun _ => cfg).last (logS l) 0 = .Read 2#u8 := la
  rcases List.suffix_cons_iff.1 s with q | s
  · cases (List.cons.inj q).1
  rcases List.suffix_cons_iff.1 s with q | s
  · obtain ⟨q, rfl⟩ := List.cons.inj q
    cases q
    have := (last_logS _).trans (congrArg (·.2.2.bytes) ((at_late 3).resolve_right (by decide)))
    obtain ⟨_, w⟩ : ∃ p, (run x3 (late.drop 3)).2.2.bytes = .swap 2 p purse := by
      have := kept
      revert this; cases (run x3 (late.drop 3)).2.2.bytes <;> simp [writes]
    obtain ⟨u, y, z, e, hu, -, hz⟩ := inv_swap (this.trans w)
    obtain rfl : u = 2#u8 := byte_eq hu
    obtain rfl : z = text _ purse_len := vec_inj (hz.trans (text_val ..).symm)
    exact .inr ⟨0, _, y, List.IsSuffix.map _ ⟨ask :: (fetch.take 3).map .got, rfl⟩, rfl, rfl, e⟩
  rcases List.suffix_cons_iff.1 s with q | s
  · cases (List.cons.inj q).1
  left
  by_contra n
  have key : ∀ f : List machine.Event, f <:+ fetch → .got (.Bytes b) :: l <:+ f.map .got ++ [fill] → False := by
    intro f hf s
    induction f with
    | nil => 
      rcases List.suffix_cons_iff.1 s with q | s
      · cases (List.cons.inj q).1
      · exact absurd s.length_le (Nat.not_succ_le_zero _)
    | cons ev f ih =>
      rcases List.suffix_cons_iff.1 s with q | s
      · obtain ⟨q, rfl⟩ := List.cons.inj q
        cases q
        have a := (last_logS _).trans (congrArg (·.2.2.bytes) (run_got t1 f))
        replace a := (congrArg actionV la).symm.trans a
        have := early hf (by simpa [full] using n)
        rw [← show _ = (run x1 f).2.2.bytes from a] at this
        cases this
      · exact ih ((List.suffix_cons ..).trans hf) s
  exact key _ List.suffix_rfl s

theorem stored_shown : ∃ c T l i o t x r, (∀ j, accept.config_ok (c j) = .ok true) ∧ Runs.Stocked c T l ∧ T i ∧
    Runs.ShowsNow c l i o t ∧ Runs.Finds c l i x r ∧ tokenV x.token = t :=
  let ⟨o, t, x, r, a, b⟩ := stored; ⟨_, _, _, 0, o, t, x, r, fun _ => cfg_ok, a, rfl, b⟩

def dirR : directory.Directory := ⟨vec [], vec [⟨0x5303#u16, vec (List.replicate num(digestBytes + 1) 3#u8), 0#u64, 100#u64⟩]⟩

noncomputable def dull : Runs.Move → Bool | .got (.Bytes b) => (readDirectory ((bytesV b.val).drop 8)).isNone | _ => true

theorem user : ∃ Read S, Keys.Common 10 0 0x5303#u16 Read S ∧ Runs.User (fun _ => cfg) (logS life) 0x5303#u16 Read 0 := by
  have v : dirV dirR = dirM := by decide +kernel
  obtain ⟨k, sh, -⟩ := gives_some (shipped_spec dirR 10#u64) (y := ⟨dirM, 0⟩) (by rw [v]; decide +kernel)
  refine ⟨_, _, common_one sh, cfg_ok, rfl, ?_⟩
  rintro o d ⟨r, hr, ho⟩ ⟨t, m, e⟩
  obtain ⟨q, s, -⟩ := cur_log (c := fun _ => cfg) (i := 0) ho m
  obtain ⟨_, i, q⟩ := List.mem_map.1 ((s.trans hr).subset List.mem_cons_self)
  obtain rfl := (Prod.mk.inj q).2
  replace i : Runs.Move.got (.Bytes t) ∈ life := i
  have g := of_ok (c_list cfg t.deref o.now) e
  rw [deref_val'] at g
  simp only [lib] at g
  split_ifs at g <;> try (cases g; done)
  have : t = text _ json_len ∨ readDirectory ((bytesV t.val).drop 8) = none := by
    rw [show life = (take.map .got ++ ask :: late.map .got) ++ .got (.Bytes (text _ json_len)) :: [.got nil, fill] by
      simp [life, fetch]] at i
    have k : ((take.map Runs.Move.got ++ ask :: late.map .got) ++ [Runs.Move.got nil, fill]).all dull := by decide +kernel
    rcases List.mem_append.1 i with q | q
    · exact .inr (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 k _ (List.mem_append_left _ q)))
    rcases List.mem_cons.1 q with q | q
    · exact .inl (machine.Event.Bytes.inj (Runs.Move.got.inj q))
    · exact .inr (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 k _ (List.mem_append_right _ q)))
  rcases this with rfl | z
  · rw [text_val, dated, List.drop_left' (by simp), readDirectory_json dirM_wf (by decide +kernel)] at g
    replace g : Except.ok (consV d) = Except.ok (ε := Err) ⟨dirM, 0⟩ := g.trans (by decide +kernel)
    exact congrArg some (dirV_inj (v.trans (congrArg Dir.Consistent.listed (Except.ok.inj g)).symm))
  · rw [z] at g; cases g

theorem reached (n) (h : n ≤ 15) : ∃ o, Runs.Visits (fun _ => cfg) (logS life) 0 o ∧ Runs.Reach cfg o ∧
    actionV o.act = (run x3 (late.drop n)).2.2.bytes := by
  obtain ⟨o, eo, ro⟩ := after_rel cfg_ok ((fetch.drop n).map .got ++ [fill])
  refine ⟨o, ⟨logS _, List.IsSuffix.map _ ?_, (congrArg _ (moves_logS _)).trans eo⟩, reach_after cfg_ok eo,
    ro.act.trans (congrArg (·.2.2.bytes) ((at_late n).resolve_right (by omega)))⟩
  exact ((List.suffix_append_self_iff.2 ((List.drop_suffix ..).map _)).trans (List.suffix_cons ..)).trans (List.suffix_append ..)

/-- There are common lists and a client of them that calls Blind. -/
theorem user_blinds : ∃ w lag k Read S c l i o, Keys.Common w lag k Read S ∧ Runs.User c l k Read i ∧ Runs.Blinds c l i o := by
  obtain ⟨Read, S, H, U⟩ := user
  obtain ⟨o, v, -, a⟩ := reached 7 (by decide)
  have : code (actionV o.act) = 4 := by
    rw [a, run_eq]; delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel
  refine ⟨_, _, _, _, _, _, _, _, o, H, U, v, ?_⟩
  cases q : o.act <;> rw [q] at this <;> first | exact ⟨_, _, rfl⟩ | cases this

/-- There are common lists, with a lag of at most a period, and a client of them that shows a token. -/
theorem home_shows : ∃ w lag k P Read S c T l i o t, Keys.Common w lag k Read S ∧ lag ≤ P ∧ Runs.Shows c T l k P Read i o t := by
  obtain ⟨Read, S, H, U⟩ := user
  obtain ⟨o, t, -, -, a, b, -⟩ := stored
  exact ⟨_, _, _, 10, _, _, _, _, _, 0, o, t, H, by decide, fun _ => cfg_ok, a, ⟨rfl, rfl⟩, fun j q _ _ => by cases q; exact ⟨U, rfl⟩, b⟩

/-- A refill reaches Post, and a challenge is for a cell. -/
theorem schedule_met : (∃ c o, Runs.Reach c o ∧ o.op = 1#u8 ∧ Runs.isPost o.act) ∧
    ∃ c o f g n o' i y, Runs.Reach c o ∧ o.move c (.begin 0#u8 f g n) = some o' ∧ Runs.For c o' i y := by
  constructor
  · obtain ⟨o, -, r, a⟩ := reached 6 (by decide)
    have : code (actionV o.act) = 5 := by
      rw [a, run_eq]; delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel
    obtain ⟨_, _, _, _, q⟩ : ∃ u f b n, o.act = .Post u f b n := by
      cases q : o.act <;> rw [q] at this <;> first | exact ⟨_, _, _, _, rfl⟩ | cases this
    refine ⟨_, o, r, by_contra fun n => ?_, q ▸ rfl⟩
    have := (rust_silent _ _ r).1 n
    simp [q, Runs.OnWallet] at this
  · obtain ⟨m, hm, -⟩ := ok_of memory_spec
    obtain ⟨n, e, h⟩ := (rel_init cfg_ok hm).move ask
    have g := h.reach.good.2
    simp only [ask, moveOf, Obj.move] at g
    erw [asked, if_neg (by decide)] at g
    obtain ⟨y, -, f⟩ := h.for g.2.1.1.2.2.1.choose_spec.1
    exact ⟨_, _, _, _, _, n, _, y, .init cfg_ok hm, e, f⟩

end Sylvanite.Impl.Tok.Cl.Wit
