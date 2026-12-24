import Honest.Code
import Model.LK.Test
import Moulin.JBytes
import Kem.ZeroSeed
/-! Controls: the premises of the claims on honest sessions can be met. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] tab tOf marks Job.made
noncomputable section

/-- Committees of 3 of 5 without a corrupt party. -/
def W5 : Num → Com := fun _ => ⟨3, 1, 5, 3, []⟩
theorem fit5 : ∀ d, (W5 d).Fit := fun _ => by simp [Com.Fit, Com.least, W5]
def hdK (w : Nat) : E2E.Head := ⟨.keygen, 0, 0, toFin (List.range 5), 0, none, 0, w⟩
def hdB (k : Key) : E2E.Head := ⟨.batch, 32, 0, toFin (List.range 5), 0, some k, 2, 3⟩
def crew (hd : E2E.Head) (name : Option Y) (file : Place → Option File) : Crew :=
  ⟨hd, name, fun _ => 0, fun _ _ => 0, fun _ => .replicate 64 0, fun _ => .replicate 64 0, file, fun _ => .replicate 64 0⟩
theorem octs0 (n : Nat) : Octs n (.replicate n 0) := ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
theorem none_bad (hd : E2E.Head) (i : Place) : ((setup W5 fit5).par hd).C i = false := by
  simp [Setup.par, setup, cmtOf, comAt, W5, Cmt.bad]
theorem cOld_nil (hd : E2E.Head) : ((setup W5 fit5).par hd).cOld = [] :=
  List.filter_eq_nil_iff.2 fun i _ => by rw [none_bad]; decide
theorem f_one (hd : E2E.Head) : ((setup W5 fit5).par hd).f = 1 := by simp [Setup.par, setup, cmtOf, comAt, W5, Cmt.f]
theorem tab_length {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]
theorem len_tOf (A : Mat) (x : Nat → Int) : (tOf A x).length = 1536 := by unfold tOf; exact tab_length _ _
theorem five : ∀ i ∈ ([0, 1, 2, 3, 4] : List Place), i.val < 5 := by decide +kernel
theorem parK (w : Nat) : let R := (setup W5 fit5).par (hdK w)
    R.kind = .keygen ∧ R.f = 1 ∧ R.S = [0, 1, 2, 3, 4] ∧ R.N = [] ∧ R.kap = 0 := ⟨rfl, f_one _, rfl, rfl, rfl⟩
theorem parB (k : Key) : let R := (setup W5 fit5).par (hdB k)
    R.kind = .batch ∧ R.f = 1 ∧ R.S = [0, 1, 2] ∧ R.N = [3, 4] ∧ R.kap = 2 ∧ R.K = 32 := ⟨rfl, f_one _, rfl, rfl, rfl, rfl⟩
theorem okK (w : Nat) : ((setup W5 fit5).par (hdK w)).Ok := by
  obtain ⟨a, b, c, d, e⟩ := parK w
  have z := cOld_nil (hdK w)
  generalize (setup W5 fit5).par (hdK w) = R at *
  refine ⟨by omega, by omega, by rw [c]; decide, by rw [c]; decide +kernel, by rw [b, c]; decide, by rw [z]; exact Nat.zero_le _, ?_, fun _ _ => d,
    fun h => absurd e h.2, ?_⟩ <;> rw [a] <;> nofun
theorem okB (k : Key) : ((setup W5 fit5).par (hdB k)).Ok := by
  obtain ⟨a, b, c, d, e, f⟩ := parB k
  have z := cOld_nil (hdB k)
  generalize (setup W5 fit5).par (hdB k) = R at *
  refine ⟨by omega, by omega, by rw [c]; decide, by rw [c]; decide +kernel, by rw [b, c]; decide, by rw [z]; exact Nat.zero_le _,
    fun _ => ⟨f, by omega⟩, fun _ h => absurd ⟨a, by omega⟩ h, fun _ => ?_, by rw [a]; nofun⟩
  unfold Par.places; rw [b, c, d, e]; decide +kernel
theorem sound_of {hd : E2E.Head} (ok : ((setup W5 fit5).par hd).Ok) (t : TaskOk hd) (name file) : (crew hd name file).Sound (setup W5 fit5) :=
  ⟨⟨ok, none_bad hd⟩, t, fun _ => ⟨octs0 _, octs0 _, Nat.two_pow_pos _⟩, fun _ => octs0 _⟩
theorem taskK {w : Nat} (h : w < 2 ^ 512) : TaskOk (hdK w) :=
  ⟨(by decide : 0 < 256), (by decide : 0 < 256), h, (by decide : 0 < 2 ^ 64), (by decide : 0 < 2 ^ 64),
    (by decide : (toFin (List.range 5)).length < 256), nofun⟩
theorem taskB {k : Key} (h : k.t.length = 1536) : TaskOk (hdB k) :=
  ⟨(by decide : 32 < 256), (by decide : 2 < 256), (by decide : 3 < 256), (by decide : 0 < 2 ^ 64), (by decide : 0 < 2 ^ 64),
    (by decide : (toFin (List.range 5)).length < 256), fun _ e => Option.some.inj e ▸ h⟩
theorem gam_zero : rowL.Gam (fun _ => 0) = 0 ∧ rowL.Gam1 (fun _ => 0) = 0 := by
  have p : ∀ i, polys (fun _ => 0) i = 0 := fun i => Sig.NP.ext' fun k => by
    rw [Sig.NP.zero_f]; show (if _ then (0 : Int) else - 0) = 0; split <;> rfl
  rw [LK.gam_eq, LK.gam1_eq]
  constructor <;> exact Sig.sumTo_eq_zero fun i _ => by rw [p i]; grind
theorem keyTest_zero : rowL.KeyTest fun _ => 0 := by
  have z : Sig.sum127 (0 : Sig.NP Int) 0 = 0 := Sig.sumTo_eq_zero fun j _ => by
    unfold Sig.NP.coeff; rw [Sig.NP.zero_f]; rfl
  have c : (0 : Sig.NP Int).coeff 0 = 0 := Sig.NP.zero_f _
  rw [LK.keyTest_iff, gam_zero.1, gam_zero.2, z, c]; decide
theorem getD_tab0 {α : Type} (f : Nat → α) (a : α) (n k : Nat) : (tab n f).getD k a = if k < n then f k else a := by
  unfold tab; split
  · next h => simp [List.getD_eq_getElem?_getD, h]
  · next h => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl
/-- Each short x that passes the test is kept by a constant sharing. -/
theorem kept_const (o : Ops) (G : List Place) (f : Nat) (y : Y) (ρ : Rho) {x : Nat → Int} (h1 : Short x) (h2 : rowL.KeyTest x) :
    ∃ F : File, Kept o G f (fun _ => some F) y ⟨ρ, tOf (o.E.xa ρ) x⟩ x ∧ ∀ j, F.pk j = .replicate 64 0 := by
  let F : File := ⟨y, ⟨ρ, tOf (o.E.xa ρ) x⟩, ⟨tab 2944 (keySec x).p, tab 1280 (keySec x).q⟩, fun _ => .replicate 64 0⟩
  have e1 : ∀ n, (tab 2944 (keySec x).p).getD n 0 = (keySec x).p n := fun n => by
    rw [getD_tab0]; split
    · rfl
    · simp only [keySec]; rw [if_neg (by omega), if_neg (by omega)]
  have e2 : ∀ n, (tab 1280 (keySec x).q).getD n 0 = (keySec x).q n := fun n => by
    rw [getD_tab0]; split
    · rfl
    · simp only [keySec]; rw [if_neg (by omega)]
  refine ⟨F, ⟨h1, h2, rfl, fun _ => F, ⟨fun n => ?_, fun n => ?_⟩,
    fun i _ => ⟨rfl, rfl, rfl, ⟨tab_length 2944 _, tab_length 1280 _⟩, fun _ _ _ => ⟨rfl, octs0 _⟩⟩⟩, fun _ => rfl⟩
  · show MM.Fit ptP f G (fun _ => (tab 2944 (keySec x).p).getD n 0) _
    rw [e1 n]; exact MM.Fit.const _ _ _ _
  · show MM.Fit ptQ f G (fun _ => (tab 1280 (keySec x).q).getD n 0) _
    rw [e2 n]; exact MM.Fit.const _ _ _ _
theorem kept_exists (o : Ops) (G : List Place) (f : Nat) : ∃ fl y k x, Kept o G f fl y k x :=
  let ⟨F, h, _⟩ := kept_const o G f (fun _ => 0) 0 (x := fun _ => 0) (fun _ _ => by simp) keyTest_zero
  ⟨_, _, _, _, h⟩
/-- The premises of Batch on crew and stored shares. -/
theorem sound_batch (o : Ops) : ∃ (C : Crew) (y : Y) (k : Key) (x : Nat → Int), C.Sound (setup W5 fit5) ∧ C.hd.kind = .batch ∧ C.hd.kh = some k ∧
    C.name = some y ∧ Kept o ((setup W5 fit5).par C.hd).places ((setup W5 fit5).par C.hd).f C.file y k x :=
  let k : Key := ⟨0, tOf (o.E.xa 0) fun _ => 0⟩
  let ⟨F, h, _⟩ := kept_const o ((setup W5 fit5).par (hdB k)).places ((setup W5 fit5).par (hdB k)).f (fun _ => 0) 0 (x := fun _ => 0)
    (fun _ _ => by simp) keyTest_zero
  ⟨crew (hdB k) (some fun _ => 0) fun _ => some F, _, k, _, sound_of (okB k) (taskB (len_tOf _ _)) _ _, rfl, rfl, rfl, h⟩

theorem zero_not_blank : ¬ blankKey (Kem.keyGen (.replicate 64 0)).1 := by
  rw [blankKey, decide_eq_true_iff]; exact Kem.zero_seed (by decide)
theorem batch_not_blank {J : Job} {U : Setup} (k : J.C.hd.kind = .batch) : ¬ J.Blank U := fun ⟨_, _, _, m, _⟩ => by
  unfold keyPlaces at m; rw [show (U.par J.C.hd).kind = .batch from k] at m; cases m
def jobK (w a b : Nat) : Job := ⟨crew (hdK w) none fun _ => none, 0, 0, [], a, b⟩
theorem keys_congr (O : Oracle) {J J' : Job} (h1 : J.C.kem = J'.C.kem) (h2 : J.C.hedge = J'.C.hedge) (nw : Bool) : J.keys O nw = J'.keys O nw := by
  funext j; rw [Job.keys, Job.keys, Job.made, Job.made, h1, h2]
theorem keys_eq (O : Oracle) (w a b : Nat) : (jobK w a b).keys O false = (jobK 0 0 0).keys O false :=
  keys_congr O (J := jobK w a b) (J' := jobK 0 0 0) rfl rfl _
theorem task_gen (i d d' w : Nat) (c c' : Com) :
    taskOf .keygen i d d' c c' none [] w = some (⟨.keygen, 0, d, toFin (List.range c.N), d, none, 0, w⟩, none) := by
  simp only [taskOf, if_true]
theorem task_eq (i w : Nat) : taskOf .keygen i (0 : Num) (0 : Num) (W5 0) (W5 0) none [] w = some (hdK w, none) := by
  have z : ((0 : Num) : Nat) = 0 := Fin.val_zero _
  rw [task_gen, z]; rfl
/-- The setting of KeygenC, for all oracles. -/
theorem set_keygen (O : Oracle) (o : Ops) (t : Tied O o) : ∃ J : Job, Set O W5 fit5 o J ∧ J.C.hd.kind = .keygen := by
  generalize hw : Moulin.bound o (comDescrOf W5 0 ((jobK 0 0 0).keys O false)) = w
  have lt : w < 2 ^ 512 := by
    rw [← hw]
    have := num_lt (b := bytesOf (o.H (255 :: comDescrOf W5 0 ((jobK 0 0 0).keys O false)))) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Fin.isLt _
    rw [length_bytesOf] at this
    exact Nat.lt_of_lt_of_eq this (by decide +kernel)
  obtain ⟨a, b, -, -, hf⟩ := fits_exists (setup W5 fit5) (hdK w) (okK w)
  refine ⟨jobK w a b, ⟨t, sound_of (okK w) (taskK lt) _ _, nofun, ⟨hf, fun ⟨_, _, _, _, b⟩ => zero_not_blank b⟩, fun i hi => ?_⟩, rfl⟩
  have l : i.val < 5 := five i hi
  have n : ¬ 128 ≤ i.val := by omega
  have eE : (jobK w a b).entry i = .keygen := rfl
  have eO : (jobK w a b).own i = 0 := if_neg n
  have eT : (jobK w a b).other i = 0 := if_neg n
  refine ⟨by show i.val % 128 < 5; omega, rfl, nofun, ?_⟩
  rw [eE, eO, eT, if_neg (by decide), decide_eq_false n, keys_eq, hw]
  exact task_eq _ _
theorem set_exists (O : Oracle) (o : Ops) (t : Tied O o) : ∃ W h J, Set O W h o J ∧ J.C.hd.kind = .keygen := ⟨W5, fit5, set_keygen O o t⟩
end
end Threshold.Moulin.Hon
