import Cost.Proof.Flurry.Names
import Cost.Proof.Flurry.Queries
/-! # The steps of the set-up that sign and test -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Front
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare rd ev_get ev_and ev_not ev_same ev_left ev_le up_num toll_ge ev_load ev_store)
open Cost.Nilas (ex_then ex_pure code_pair size_nat code_of_sized)
variable {F : Form} {Q σ τ α β : Type} {R : Q → Type} {J : Port Q R} {v w : Val} {c c' : Code} {n m b k W γ s σ' κ : ℕ}
  {X : Server F R τ} {T : ℕ → Rep τ} {core look head extra : Code} {ek : Party F.G → Bytes} {own : Party F.G → PairKey}

theorem few [h : Fine F] : 1 ≤ F.N ∧ F.N ≤ 128 := ⟨by have := h.out; unfold Form.Ok at this; omega, h.out.2.2.1⟩
instance (priority := 1100) [Fine F] : Sized (.num F.N) 9 := Range.sized_num' (k := 8) ((few (F := F)).2.trans_lt (by decide))
instance (priority := 1100) [Fine F] : Sized (.num (F.N - 1)) 9 := Range.sized_num' (k := 8) (by have := (few (F := F)).2; omega)
instance (priority := 1100) [Fine F] : Sized (.num F.G.N) 9 := inferInstanceAs (Sized (.num F.N) 9)
theorem party_size [Fine F] (i : Party F.G) : (code i).size ≤ 8 := size_place few.2 i
variable (F) in
theorem corrupt_made [Fine F] : Made 5000 fun c => ∀ v, Ev lib v F.C asSet c 5000 := by
  have n := (few (F := F)).2
  have s := settled_spec (F.C.map Fin.valEmbedding) 127
  rw [wd_eq] at s
  refine ⟨settledCode (F.C.map Fin.valEmbedding) 127, fun v => ⟨_, _, run_quote lib v _, fun i => (s.1 i.val).trans (congrArg code (propext ?_)),
    s.2.trans (by norm_num [size_log])⟩, (size_quote _).trans_le (s.2.trans (by norm_num [size_log]))⟩
  have : i.val < F.N := i.isLt
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨_, j, a, b⟩ => Fin.ext b ▸ a, fun a => ⟨by omega, i, a, rfl⟩⟩
theorem ev_mem [Data α] [Membership α β] {x : α} {y : β} {m'} (h : Ev lib v y asSet c m) (h' : Ev lib v x (sized b) c' m') :
    Ev lib v (x ∈ y) (sized 2) (ap .get c c') (m + m' + 2 * b + 2) := (evMem (h := h) (h' := h')).le (by omega)
theorem ev_table {f : Fin k → α} {r : Rep α} (hk : k ≤ 128) (h : ∀ i : Fin k, Ev lib (pair v (code i)) (f i) r c m) :
    Ev lib v f (table r) (upToBy (.num k) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (128 * m + 8000) :=
  (evTable (s := fun _ => r) (hn := up_num hk) (h := fun i => i.ok.1 ▸ h i.a)).le (by norm_num [size_log]; omega)
theorem ev_all {p : Fin k → Prop} {N : ℕ} (hk : k ≤ N) (hN : N ≤ 128) (h : ∀ i : Fin k, Ev lib (pair v (code i)) (p i) (sized b) c m) :
    Ev lib v (∀ i, p i) (sized 2) (upToBy (.num k) (.num 1) (.ite .snd (.comp c .fst) (.num 0))) (N * (m + 40) + 30) := by
  have : N.size ≤ 8 := Nat.size_le.2 (by omega)
  refine (evAll (hn := up_num hk) (h := fun i => i.ok.1 ▸ h i.a)).le ?_
  have := Nat.mul_le_mul_left N (show 1 + max (1 + m + 1) 1 + 1 + 2 * N.size + 17 ≤ m + 40 by omega); omega
theorem ev_imp {p p' : Prop} {a m'} (h : Ev lib v p (sized a) c m) (h' : p → Ev lib v p' (sized 2) c' m') : Ev lib v (p → p') (sized 2) (.ite c c' (.num 1)) (m + m' + 3) :=
  (h.branch (fun _ => test_zero) (fun e => (h' e).test (by simp [e])) fun e => ev_true fun x => absurd x e).le (by simp; omega)

/-! ## The strings -/
variable [Fine F]
omit [Fine F] in
theorem mask_made (N : ℕ) (n : N ≤ 128) : Made 300 fun c => ∀ D : Finset (Fin N),
    Ev lib (code D) (List.ofFn fun j => (if j ∈ D then 1 else 0 : Fin 256)) (sized 1026) c 320000 := by
  have : Fixed N := ⟨⟩
  have s : N.size ≤ 8 := Nat.size_le.2 (by omega)
  have : Sized (.num N) 9 := Range.sized_num' (k := 8) (by omega)
  have : Sized (.num (N - 1)) 9 := Range.sized_num' (k := 8) (by omega)
  apply Exists.intro
  refine ⟨fun D => ?_, ?_⟩
  · have a := (ev_load (f := fun j => decide (j ∈ D)) n (rd (E := lib) (v := code D) .id 1 rfl)).keep fun u p =>
      evBytes (f := fun j : Fin N => (if j ∈ D then 1 else 0 : Fin 256)) (b := 2) (h := fun i => (ev_get (ev_left (ev_snd p) i.w) (ev_snd i.ok)).as fun _ x => by
        rw [show _ = _ from x]; by_cases e : i.a ∈ D
        exacts [by rw [if_pos e, decide_eq_true e]; exact ⟨rfl, le_rfl⟩, by rw [if_neg e, decide_eq_false e]; exact ⟨rfl, by decide⟩])
    refine (a.as fun _ x => ⟨x.1, x.2.trans (by omega)⟩).le ?_
    rw [wd_eq]; clear a; norm_num [wd_eq, size_log 128]
    generalize N.size = j at *
    nlinarith
  · exact Sized.out.trans (by norm_num [wd_eq, size_log 8, size_log 1, size_log 0])
variable (F) in
theorem vouch_made : Made 2000 fun c => ∀ (h : Bytes) (r : Vouch F.G) B, h.length ≤ 64 → (code r).size ≤ B →
    Ev lib (pair (code h) (code r)) ((strings F.G F.kit).vouch h r) (sized (B + 2 ^ 12)) c (40 * B + 400000) := by
  apply Exists.intro
  refine ⟨fun h r B l e => ?_, ?_⟩
  · let v := pair (code h) (code r)
    have e' : (code r.D).size + ((code r.kid).size + ((code r.pk).size + (code r.terms).size + 1) + 1) + 1 ≤ B := e
    have h₁ : Ev lib v h (sized 514) .fst 1 := rd .fst 1 (sized_pack.2 ⟨rfl, by omega⟩)
    have pk : Ev lib v r.pk (sized (code r.pk).size) _ 7 := rd (.comp .fst (.comp .snd (.comp .snd .snd))) 7 ⟨rfl, le_rfl⟩
    have tm : Ev lib v r.terms (sized (code r.terms).size) _ 7 := rd (.comp .snd (.comp .snd (.comp .snd .snd))) 7 ⟨rfl, le_rfl⟩
    have kid : Ev lib v r.kid (sized 514) _ 5 := rd (.comp .fst (.comp .snd .snd)) 5 ⟨rfl, Nilas.dig_size _⟩
    have D : Ev lib v (mask r.D) (sized 1026) _ _ := evAfter (c' := .comp .fst .snd) ((mask_made F.N few.2).spec r.D) rfl
    have len : Ev lib v (Fin.ofNat 256 h.length) (sized 9) _ _ := (inferInstance : Ev lib v h.length (sized (wd 514)) _ _).as fun _ x =>
      ⟨x.1.trans (congrArg num (Nat.mod_eq_of_lt (show h.length < 256 by omega)).symm), x.1 ▸ size_nat (k := 8) (show h.length < 2 ^ 8 by omega)⟩
    have zero : Ev lib v (0 : Fin 256) (sized 1) (.num 0) 1 := rd (.num 0) 1 ⟨rfl, le_rfl⟩
    rw [vouch_eq]
    have one : Ev lib v (1 : Fin 256) (sized 2) (.num 1) 2 := rd (.num 1) 2 ⟨rfl, le_rfl⟩
    have all : Ev lib v ((0 : Fin 256) :: (1 : Fin 256) :: (0 : Fin 256) :: Fin.ofNat 256 h.length :: (h ++ (mask r.D ++ (List.ofFn r.kid ++ (r.pk ++ r.terms))))) (sized _) _ _ := inferInstance
    have := wd_le (code r.pk).size
    exact all.mono (fun _ => sized_le (by omega)) (by generalize wd (code r.pk).size = j at *; norm_num [wd_eq, size_log]; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (F) in
theorem pair_made : Made 700 fun c => ∀ (h : Bytes) (x : Party F.G × Party F.G × Bytes), h.length ≤ 64 → Small x.2.2 →
    Ev lib (pair (code h) (code x)) ((strings F.G F.kit).pair h x) (sized 34000) c 600000 := by
  have n := (few (F := F)).2
  apply Exists.intro
  refine ⟨fun h x l e => ?_, ?_⟩
  · let v := pair (code h) (code x)
    have h₁ : Ev lib v h (sized 514) .fst 1 := rd .fst 1 (sized_pack.2 ⟨rfl, by omega⟩)
    have ct : Ev lib v x.2.2 (sized (2 ^ 15)) _ 5 := rd (.comp .snd (.comp .snd .snd)) 5 ⟨rfl, e⟩
    have i : Ev lib v (Fin.ofNat 256 x.1) (sized 8) _ 3 := rd (.comp .fst .snd) 3
      ⟨congrArg num (Nat.mod_eq_of_lt (show x.1.val < 256 from x.1.isLt.trans_le (n.trans (by decide)))).symm, party_size x.1⟩
    have j : Ev lib v (Fin.ofNat 256 x.2.1) (sized 8) _ 5 := rd (.comp .fst (.comp .snd .snd)) 5
      ⟨congrArg num (Nat.mod_eq_of_lt (show x.2.1.val < 256 from x.2.1.isLt.trans_le (n.trans (by decide)))).symm, party_size x.2.1⟩
    have len : Ev lib v (Fin.ofNat 256 h.length) (sized 9) _ _ := (inferInstance : Ev lib v h.length (sized (wd 514)) _ _).as fun _ x =>
      ⟨x.1.trans (congrArg num (Nat.mod_eq_of_lt (show h.length < 256 by omega)).symm), x.1 ▸ size_nat (k := 8) (show h.length < 2 ^ 8 by omega)⟩
    have one : Ev lib v (1 : Fin 256) (sized 2) (.num 1) 2 := rd (.num 1) 2 ⟨rfl, le_rfl⟩
    rw [pair_eq]
    have zero : Ev lib v (0 : Fin 256) (sized 1) (.num 0) 1 := rd (.num 0) 1 ⟨rfl, le_rfl⟩
    have all : Ev lib v ((0 : Fin 256) :: (1 : Fin 256) :: (1 : Fin 256) :: Fin.ofNat 256 h.length :: (h ++ (Fin.ofNat 256 x.1 :: Fin.ofNat 256 x.2.1 :: x.2.2))) (sized _) _ _ := inferInstance
    exact all.mono (fun _ => sized_le (by decide)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The desk beside the server's state -/
/-- The desk, the server's state, and a fact on the signatures that passed and on that state. -/
def At (W n : ℕ) (ek : Party F.G → Bytes) (own : Party F.G → PairKey) (T : Rep τ) (Φ : ℕ → τ → Prop) : Rep (Board F × τ) :=
  fun s z => Laid W n ek own s.1 z.fst ∧ T s.2 z.snd ∧ Φ s.1.passed.length s.2
variable {S : Rep τ} {Φ Φ' : ℕ → τ → Prop}
omit [Fine F] in
theorem ev_set {x : α} {y : β} {z : σ} {r : Rep α} {r' : Rep β} {r'' : Rep σ} {m'} (j : ℕ) (h : Ev lib v x r c m) (h' : Ev lib v y r' c' m')
    (e : ∀ u u', r x u → r' y u' → r'' z (setVal j u u')) : Ev lib v z r'' (.comp (setAt j) (.pair c c')) (m + m' + 10 * j + 7) :=
  (h.via h' fun u u' p p' => (⟨_, _, run_setAt lib u' j u, e u u' p p', le_rfl⟩ : Ev lib _ z r'' _ _)).le (by omega)
variable (F) in
/-- On (the code of a party and a string, the desk): the desk with the string signed. -/
theorem signed_made : Made 2100 fun c => ∀ W n ek own (d : Board F) w (y : Party F.G × Bytes) B, (code y.2).size ≤ B → Laid W n ek own d w →
    Ev lib (pair (code y) w) ({ d with signed := y :: d.signed } : Board F) (Laid W n ek own) c (140 * B + 722000) := by
  have hN := (few (F := F)).2
  apply Exists.intro
  refine ⟨fun W n ek own d w y B e p => ?_, ?_⟩
  · have sz : (code y).size ≤ B + 9 := by have := party_size y.1; change (code y.1).size + (code y.2).size + 1 ≤ _; omega
    have one : Ev lib (pair (code y) w) ({ d with signed := y :: d.signed } : Board F) (Laid W n ek own) _ _ :=
      (evAfter (v := pair (code y) w) (c' := .comp .snd .fst) ((name_made F.N hN).spec y.2 B e) rfl).keep fun u x => by
      let v := pair (pair (code y) w) u
      have d₀ : Ev lib v d (fun _ z => z = w) (.comp .snd .fst) 3 := rd _ 3 rfl
      have s₀ : Ev lib v d.signed asSet _ _ := ev_nth 4 d₀ fun _ e => e ▸ p.signed
      have s₁ : Ev lib v (y :: d.signed) asSet _ _ := s₀.insert (rd (r := sized (B + 9)) (.comp .fst .fst) 3 ⟨rfl, sz⟩) (by simp)
      have t₀ : Ev lib v () (fun _ z => z = at' 5 w) _ _ := ev_nth 5 d₀ fun _ e => e ▸ rfl
      have t₁ : Ev lib v () (fun _ z => ∀ h : Bytes, h.length ≤ 64 → z.get (code h).path = code (Taken { d with signed := y :: d.signed } h)) _ _ :=
        (rd (E := lib) (v := v) (.comp .snd .snd) 3 x.2).branch (fun _ => test_zero)
          (fun k => (t₀.op .put (k := 2 * 2050) ((rd (E := lib) (v := v) (.comp .fst .snd) 3 x.1).two (rd (r := fun (_ : Unit) z => z = num 1) (x := ()) (.num 1) 2 rfl))
            fun t _ ht ⟨a, a', e, ha, ha'⟩ => by
              subst e ht ha'
              refine ⟨fun h l => ?_, Nat.mul_le_mul_left 2 ha.2⟩
              change (((at' 5 w).put a.path (num 1))).get _ = _
              rw [ha.1, get_put, p.taken h l]
              have := reserved_iff (G := F.G) F.kit hN (m := y.2) l
              split_ifs with e
              · have : Taken { d with signed := y :: d.signed } h := ⟨y, by simp, this.2 ⟨(code_inj e).symm, k⟩⟩
                simp [code, this]
              · exact congrArg code (propext (by simp only [Taken, List.mem_cons, exists_eq_or_imp, this]; exact ⟨.inr, fun u => u.elim (fun u => absurd (congrArg code u.1.symm) e) id⟩))))
          fun k => t₀.as fun _ e h l => by
            rw [e, p.taken h l]
            have := reserved_iff (G := F.G) F.kit hN (m := y.2) l
            exact congrArg code (propext (by simp only [Taken, List.mem_cons, exists_eq_or_imp, this]; exact ⟨.inr, fun u => u.elim (fun u => absurd u.2 k) id⟩))
      exact ev_set 5 (ev_set (z := ()) (r'' := fun _ z => ∃ a, z = setVal 4 w a ∧ asSet (y :: d.signed) a) 4 d₀ s₁ fun _ a e q => ⟨a, e ▸ rfl, q⟩) t₁
        fun _ a' ⟨a, e, q⟩ q' => by
          subst e
          exact ⟨p.h, p.vk, p.sent, p.joined, q, q', p.passed, p.ek, p.own⟩
    exact one.le (by simp; omega)
  · exact Sized.out.trans (by decide +kernel)
variable (P : Serves X J T core look head extra W γ s σ' κ) {W' : ℕ}
include P
omit [Fine F] in
theorem ac_ext {x : Ext F.G F.kit.kem} {r : Rep (x.Ans (stock F.L))} {t : ℕ} (h : ∀ s z, T k s z → Ex lib 0 J (pair (code x) z) (X.extra x s) r extra t) :
    Ac J (code x) (At W' n ek own (T k) Φ) ((Setup.ext x).under X.host) r (At W' n ek own (T k) Φ)
      (.comp (.pair (.pair (.num 1) .snd) (.comp .snd .fst)) (.pair .id (.comp extra (.pair .fst (.comp .snd .snd))))) (t + 17) :=
  (ac_up (x := fun s => X.extra x s.2) (fun s => by simp only [under_run, Setup.ext, up_run, Common.serve_map, Common.serve_call, Server.host, Functor.map_map])
    fun s z u => (h s.2 z.snd u.2.1).after (k := 5) rfl).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) le_rfl
abbrev signsCode (F : Form) [Fine F] (extra : Code) : Code := acBind (.pair (.pair (.num 1) (.num 0)) (.pair (.comp (signed_made F).code (.pair .fst (.comp .fst .snd))) (.comp .snd .snd)))
  (.comp (.comp (.pair (.pair (.num 1) .snd) (.comp .snd .fst)) (.pair .id (.comp extra (.pair .fst (.comp .snd .snd))))) (.pair (.comp (.pair (.num 0) .fst) .fst) .snd))
theorem ac_signs (i : Party F.G) (y : Bytes) {B : ℕ} (e : (code y).size ≤ B) (hB : B ≤ big W + 2 ^ 12) :
    Ac J (code (i, y)) (At W' n ek own (T k) Φ) ((signs i y).under X.host) (sized (2 ^ 17)) (At W' n ek own (T k) Φ) (signsCode F extra) (σ' + 140 * B + 723000) := by
  rw [signs, (morph_under X.host).bind]
  exact (ac_bind (r := any) (S' := At W' n ek own (T k) Φ) (ac_write (S := At W' n ek own (T k) Φ) (a := PUnit.unit) (f := fun s => ({ s.1 with signed := (i, y) :: s.1.signed }, s.2)) (fun _ => rfl) trivial fun s z u =>
    (Short.ev_both (evAfter ((signed_made F).spec W' n ek own s.1 z.fst (i, y) B e u.1) (k := 5) rfl) (rd (r := T k) (.comp .snd .snd) 3 u.2.1)).as
      fun _ x => ⟨x.1, x.2, u.2.2⟩) (fun _ _ => id) fun z => ac_at (ac_ext P fun s z u => P.sign k i y s z u (e.trans hB)) (k := 3) rfl).mono
    (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (by omega)
omit P in
theorem still_served {Q₀ : Type} {R₀ : Q₀ → Type} (g : (x : Q₀) → τ → Prog Q R (R₀ x)) (t : τ) : ∀ p : Prog Q₀ R₀ α,
    p.serve (fun x s => (·, s) <$> g x s) t = (·, t) <$> p.via (g · t)
  | .ret _ => rfl
  | .draw _ k => congrArg _ (funext fun b => still_served g t (k b))
  | .ask x k => (Cost.bind_bind ..).trans (.trans (congrArg _ (funext fun r => still_served g t (k r))) (Cost.bind_bind ..).symm)
omit P [Fine F] in
theorem asked_served (p : Common.P α) (t : τ) : (p.via fun y => (Strong.askH y).via fun x => call (R := Setup.Below F.G (stock F.L) F.kit.kem) (.inl x)).serve X.host t =
    (·, t) <$> p.via (X.look · t) := by
  rw [Common.serve_via, ← still_served (fun y t => X.look y t)]
  refine congrArg (Prog.serve · p t) (funext₂ fun y t => ?_)
  simp only [Strong.askH, Common.via_map, Common.via_call, Common.serve_map, Common.serve_call, Server.host, X.looks, Functor.map_map, Option.getD_some]
omit P [Fine F] in
theorem accepts_via (h : Bytes → Prog Q R Out) (a : PK) (y : Bytes) (g : Sig) : (accepts call 55 a y g : Common.P Prop).via h = accepts h 55 a y g := by
  simp only [accepts, verify, recompute, Common.digest, Common.via_bind, Common.via_call, Common.via_pure]
omit P [Fine F] in
theorem tested_under (p : Board F → Common.P Prop) {p' : Board F × τ → Prog Q R Prop} (e : ∀ s, (p s.1).via (X.look · s.2) = p' s) (f : Prop → Act (Board F) (Setup.Below F.G (stock F.L) F.kit.kem) α) :
    (get >>= fun d => up ((p d).via fun y => (Strong.askH y).via fun x => call (Sum.inl x)) >>= f : Act (Board F) (Setup.Below F.G (stock F.L) F.kit.kem) α).under X.host =
      (OptionT.mk fun s => (fun a => (some a, s)) <$> p' s : Act _ R Prop) >>= fun ok => (f ok).under X.host := funext fun s => by
  refine Eq.trans (b := ((up ((p s.1).via fun y => (Strong.askH y).via fun x => call (Sum.inl x)) >>= f : Act (Board F) (Setup.Below F.G (stock F.L) F.kit.kem) α).under X.host).run s) rfl ?_
  rw [(morph_under X.host).bind]
  refine (act_run_bind ..).trans (.trans ?_ (act_run_bind ..).symm)
  rw [under_run, up_run, Common.serve_map, asked_served, Functor.map_map, Functor.map_map, e]; rfl
omit P [Fine F] in
theorem verify_eq (L : ℕ) (a : (stock L).PK) (y : Bytes) (g : (stock L).Sig) : (stock L).verify a y g = accepts call 55 (.of a.1 a.2) y g := rfl
omit P [Fine F] in
theorem passes_under (i : Party F.G) (y : Bytes) (g : Sig) : (passes (G := F.G) (I := stock F.L) (K := F.kit.kem) i y g).under X.host = (OptionT.mk fun s => (fun a => (some a, s)) <$>
      onH (X.look · s.2) (accepts (bare γ).hash 55 (.of (s.1.vk i).1 (s.1.vk i).2) y g) : Act _ R Prop) >>= fun ok => test ok >>= fun _ =>
      (modify fun d : Board F => { d with passed := (i, y, g) :: d.passed } : Act (Board F) (Setup.Below F.G (stock F.L) F.kit.kem) PUnit).under X.host := by
  refine (tested_under (fun d => (stock F.L).verify (d.vk i) y g) (p' := fun s => onH (X.look · s.2) (accepts (bare γ).hash 55 (.of (s.1.vk i).1 (s.1.vk i).2) y g))
    (fun s => (congrArg (Prog.via (X.look · s.2)) (verify_eq F.L (s.1.vk i) y g)).trans (by rw [← accepts_via (bare γ).hash, Range.onH_hash])) _).trans ?_
  simp only [(morph_under X.host).bind, (morph_under X.host).test]
abbrev testCode (look : Code) : Code := .comp (overLook (accepts_made 55 (by decide)).code look) (.pair (.pair
  (.comp key_made.code (ap .get (.comp (nth 1) (.comp .fst .snd)) (.comp .fst .fst)))
  (.pair (.comp .fst (.comp .snd .fst)) (.comp sig_made.code (.comp .snd (.comp .snd .fst))))) (.comp .snd .snd))
abbrev passesCode (look : Code) : Code := acBind (.comp (.pair (.pair (.num 1) .snd) (.comp .snd .fst)) (.pair .id (testCode look)))
  (acBind (.pair (.ite (.comp .snd .fst) (.pair (.num 1) (.num 0)) (.num 0)) .snd) (.pair (.pair (.num 1) (.num 0))
    (.pair (.comp (setAt 6) (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .fst .fst)) (.comp (nth 6) (.comp .fst .snd))))) (.comp .snd .snd))))
theorem ac_passes (i : Party F.G) (y : Bytes) (g : Sig) (e : (code y).size ≤ big W' + 2 ^ 12) (e' : (code g).size ≤ W') (hΦ : ∀ j t, Φ j t → j < n * 128 ∧ Φ' j t ∧ Φ' (j + 1) t) :
    Ac J (code (i, y, g)) (At W' n ek own (T k) Φ) ((passes i y g).under X.host) any (At W' n ek own (T k) Φ') (passesCode look)
      (460000000 + 4 * toll γ (big W' + 2 ^ 15) + 30 * big W') := by
  let B := big W' + 2 ^ 12
  rw [passes_under (γ := γ)]
  have sz : (code (i, y, g)).size ≤ 2 * big W' := by
    have := party_size i; change (code i).size + ((code y).size + (code g).size + 1) + 1 ≤ _; unfold big at *; omega
  have a := toll_ge γ 23000; have a' := toll_ge γ B; have a'' := toll_ge γ 0
  have := toll_mono γ (show 23000 + 1088 ≤ big W' + 2 ^ 15 by omega); have := toll_mono γ (show B + 1088 ≤ big W' + 2 ^ 15 by omega)
  have := toll_mono γ (show 0 + 1088 ≤ big W' + 2 ^ 15 by omega)
  refine (ac_bind (S' := At W' n ek own (T k) Φ) (ac_up (r := sized 2) (fun _ => rfl) fun s z u => Ex.from (x := ()) (r := fun (_ : Unit) t => ∃ a,
      t = pair a z.snd ∧ both pkey (both (sized B) (sigOf B)) (PK.of (s.1.vk i).1 (s.1.vk i).2, y, g) a) (((Short.ev_both
        ((ev_get (ev_nth 1 (rd (r := Laid W' n ek own) (.comp .fst .snd) 3 u.1) fun _ x => x.vk) (rd (r := sized 8) (.comp .fst .fst) 3 ⟨rfl, party_size i⟩)).comp
          fun _ x => x ▸ key_made.spec lib (s.1.vk i))
        (Short.ev_both (rd (r := sized B) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, e⟩)
          (evAfter (sig_made.spec g B (by unfold B big; omega)) (k := 5) rfl))).two (rd (r := fun (_ : Unit) t => t = z.snd) (x := ()) (.comp .snd .snd) 3 rfl)).as
        fun _ ⟨a, _, x, p, p'⟩ => ⟨a, p' ▸ x, p⟩) fun _ ⟨a, x, p⟩ => x ▸ ex_look P.price (fun y => P.look k y s.2 z.snd u.2.1) (ex_bare ((accepts_made 55 (by decide)).spec _ B _ _ _ a p)))
    (fun s z u => ⟨u.1, u.2.1, (hΦ _ _ u.2.2).2.1⟩) fun ok => ac_bind (ac_test fun s z u => rd (.comp .snd .fst) 3 ok.ok) (fun s z u => ⟨u.1, u.2.1, (hΦ _ _ u.2.2).2.1⟩)
      fun _ => ac_write (r := any) (a := PUnit.unit) (f := fun s => ({ s.1 with passed := (i, y, g) :: s.1.passed }, s.2)) (fun _ => rfl) trivial fun s z u =>
        (Short.ev_both (ev_set (r'' := Laid W' n ek own) (z := { s.1 with passed := (i, y, g) :: s.1.passed }) 6 (rd (r := fun (_ : Unit) t => t = z.fst) (x := ()) (.comp .fst .snd) 3 rfl)
          ((rd (r := sized (2 * big W')) (x := (i, y, g)) (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, sz⟩).two (ev_nth 6 (rd (r := Laid W' n ek own) (.comp .fst .snd) 3 u.1) fun _ x => x.passed))
          fun _ _ x ⟨a, a', x', q, q'⟩ => by
            subst x x'
            have p := u.1
            exact ⟨p.h, p.vk, p.sent, p.joined, p.signed, p.taken, (many.cons q q').le (hΦ _ _ u.2.2).1, p.ek, p.own⟩)
          (rd (r := T k) (.comp .snd .snd) 3 u.2.1)).as fun _ x => ⟨x.1, x.2, (hΦ _ _ u.2.2).2.2⟩).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (by unfold B big at *; omega)
end Cost.Flurry.Front
