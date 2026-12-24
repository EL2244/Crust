import Cost.Proof.Flurry.Signs
/-! # The layer of the set-up as code -/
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
open Cost.Range (onH bare rd ev_get ev_and ev_not ev_same ev_left ev_le up_num toll_ge ev_load ev_store ev_none maybe_code)
open Cost.Nilas (ex_then ex_pure ex_if ex_opt code_pair code_some size_nat code_of_sized size_fn)
variable {F : Form} [Fine F] {Q τ α β : Type} {R : Q → Type} {J : Port Q R} {v w : Val} {c c' : Code} {n m b k W W' γ s σ κ : ℕ}
  {X : Server F R τ} {T : ℕ → Rep τ} {core look head extra : Code} {ek : Party F.G → Bytes} {own : Party F.G → PairKey} {Φ : ℕ → τ → Prop}

abbrev Move' (F : Form) (α : Type) := Act (Board F) (Setup.Below F.G (stock F.L) F.kit.kem) α
/-- On (a context, the desk, the server's state): the result as a code, beside the state. -/
abbrev closeCode (c : Code) : Code := .comp (.pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) .snd) c
omit [Fine F] in
theorem ac_close [Data α] {p : Move' F α} {S S' : Rep (Board F × τ)} (h : Ac J v S (p.under X.host) (sized b) S' c n) {d t} (u : S (d, t) w) :
    Ex lib 0 J (pair v w) ((p.run d).serve X.host t) (fun y z => sized (b + 3) y.1.1 z.fst ∧ S' (y.1.2, y.2) z.snd) (closeCode c) (n + 20) := by
  have e : (p.run d).serve X.host t = (fun r => ((r.1, r.2.1), r.2.2)) <$> (p.under X.host).run (d, t) := by rw [under_run, Functor.map_map]; exact (id_map _).symm
  refine ⟨?_⟩
  rw [e, run]
  refine (h (d, t) w u).out.bind ?_
  rintro ⟨o, y⟩ ⟨z, j⟩ g ⟨⟨p₁, p₂⟩, l⟩
  cases o with
  | none =>
    have : run lib (.pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) .snd) z = pure (pair (num 0) z.snd, 3 + 1 + 1 + 1 + 1) := by
      rw [run, run]; change Prog.bind (Prog.bind (if z.fst.fst = num 0 then _ else _) _) _ = _; rw [if_pos (by rw [show z.fst = num 0 from p₁]; rfl)]; rfl
    change Sim _ _ _ _ (Prog.bind (run lib _ z) _); rw [this]
    exact .ret ⟨⟨⟨rfl, Nat.le_add_left 1 (b + 2)⟩, p₂⟩, by simp only at *; omega⟩
  | some a =>
    have : run lib (.pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) .snd) z = pure (pair (pair (num 1) z.fst.snd) z.snd, 3 + 6 + 1 + 1 + 1) := by
      rw [run, run]; change Prog.bind (Prog.bind (if z.fst.fst = num 0 then _ else _) _) _ = _; rw [if_neg (by rw [p₁.1]; simp)]; rfl
    change Sim _ _ _ _ (Prog.bind (run lib _ z) _); rw [this]
    exact .ret ⟨⟨⟨congrArg (pair (num 1)) p₁.2.1, size_tag le_rfl p₁.2.2⟩, p₂⟩, by simp only at *; omega⟩
omit [Fine F] in
theorem reply_code : ∀ {x : Call F.G}, Tame x → ∀ r : x.Reply, code (α := x.Reply) r = Data.code (self := instDataOption) r := by
  intro x h r; cases x <;> first | rfl | cases h
section
omit [Fine F]
theorem sized_maybe [Data α] {o : Option α} (h : sized b o w) : maybe (sized b) o w := Sub.out (r := (sized b : Rep (Option α))) o w h
variable {S S' S'' : Rep (Board F × τ)} {p p' : Move' F α} {r : Rep α} {r' : Rep β} {c'' : Code} {n' : ℕ}
theorem au_bind {f : α → Move' F β} (h : Ac J v S (p.under X.host) r S' c n) (hS : ∀ s w, S' s w → S'' s w) (h' : ∀ z : Held r, Ac J (pair v z.w) S' ((f z.a).under X.host) r' S'' c' n') :
    Ac J v S ((p >>= f).under X.host) r' S'' (acBind c c') (n + n' + 24) := (morph_under X.host).bind _ _ p f ▸ ac_bind h hS h'
theorem au_test {Y : Prop} (h : ∀ s w, S s w → Ev lib (pair v w) Y (sized b) c n) :
    Ac J v S ((test Y : Move' F _).under X.host) (fun _ _ => Y) S (.pair (.ite c (.pair (.num 1) (.num 0)) (.num 0)) .snd) (n + 7) := ac_test h
theorem au_pure {a : α} (h : ∀ s w, S s w → Ev lib (pair v w) a r c n) : Ac J v S ((pure a : Move' F _).under X.host) r S (.pair (.pair (.num 1) c) .snd) (n + 5) := ac_pure h
theorem au_ite {Y : Prop} {_ : Decidable Y} (h : ∀ s w, S s w → Ev lib (pair v w) Y (sized b) c m) (h₁ : Y → Ac J v S (p.under X.host) r S' c' n)
    (h₂ : ¬ Y → Ac J v S (p'.under X.host) r S' c'' n') : Ac J v S ((if Y then p else p').under X.host) r S' (.ite c c' c'') (m + n + n' + 1) :=
  apply_ite (Act.under X.host) Y p p' ▸ (ac_ite h h₁ h₂).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (by omega)
theorem ex_if' {Y : Prop} {_ : Decidable Y} {x y : Prog Q R α} (h : Ev lib v Y (sized b) c m) (h' : Y → Ex lib 0 J v x r c' n) (h'' : ¬ Y → Ex lib 0 J v y r c'' n') :
    Ex lib 0 J v (if Y then x else y) r (.ite c c' c'') (m + n + n' + 1) := (ex_if h h' h'').mono (fun _ _ => id) (by omega)
theorem ev_case {o : Option α} (f : Option α → β) (h : Ev lib v o (maybe r) c m) (h' : Ev lib v (f none) r' c' n) (h'' : ∀ z : Held r, Ev lib (pair v z.w) (f (some z.a)) r' c'' n') :
    Ev lib v (f o) r' (onSome c c' c'') (m + n + n' + 11) := (h.caseOption f h' h'').le (by omega)
theorem au_each (hk : k ≤ 128) {f : Fin k → Move' F α} (I : ℕ → Rep (Board F × τ)) (down : ∀ i s w, I (i + 1) s w → I i s w) {a₀ : α} (h₀ : r a₀ (num 0))
    (h : ∀ i (j : Fin k), Ac J (pair v (code j)) (I (i + 1)) ((f j).under X.host) r (I i) c n) : Ac J v (I k) ((each k f).under X.host) (table r) (I 0)
      (foldCode (places_made k hk).code (.pair (.pair (.num 1) (.num 0)) .snd) (turnCode c)) (k * (n + 200) + 1300) := (morph_under X.host).each f ▸ ac_each hk I down h₀ h
end
variable (P : Serves X J T core look head extra W γ s σ κ)
include P
abbrev belowCode (core : Code) : Code := .comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))) (.pair .id (.comp core (.pair .fst (.comp .snd .snd))))
omit [Fine F] in
theorem ac_below {x : Call F.G} (hk : k < 2 ^ 66) (hx : Tame x) (e : (code x).size ≤ W) :
    Ac J (code x) (At W' n ek own (T k) fun _ _ => True) ((Setup.below x).under X.host) (sized (2 ^ 23)) (At W' n ek own (T (k + 1)) fun _ _ => True) (belowCode core) (s + 22) := by
  rintro ⟨d, t⟩ z u
  have e₀ : ((Setup.below x : Move' F _).under X.host).run (d, t) = (fun r => (r.1, d, r.2)) <$> X.core x t := by
    simp only [under_run, Setup.below, act_run_bind, up_run, bind_map_left, need_run, bind_pure_comp, Common.serve_map, Common.serve_call, Server.host, Functor.map_map]
  rw [e₀]
  refine (Ex.mapBy ((P.core k x t z.snd hk hx e u.2.1).after (k := 5) rfl) fun y => (⟨pair y.w.fst (pair z.fst y.w.snd), 13, rfl, ⟨?_, u.1, y.ok.2, trivial⟩, le_rfl⟩ :
    Ev lib _ (y.a.1, d, y.a.2) (both (maybe (sized (2 ^ 23))) (At W' n ek own (T (k + 1)) fun _ _ => True)) _ 13)).mono (fun _ _ => id) le_rfl
  exact sized_maybe (α := x.Value) ⟨y.ok.1.1.trans (reply_code hx _), y.ok.1.2⟩
omit [Fine F] P in
theorem ac_from {σ' : Type} {S S' : Rep σ'} {p : Act σ' R α} {r : Rep α} {y : β} {r' : Rep β} (h : Ev lib v y r' c' m) (h' : ∀ u, r' y u → Ac J u S p r S' c n) :
    Ac J v S p r S' (.comp c (.pair (.comp c' .fst) .snd)) (n + m + 5) :=
  let ⟨u, j, e, x, l⟩ := h.out; (ac_at (h' u x) e).mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (by omega)
abbrev top : ℕ → τ → Prop := fun _ _ => True
omit [Fine F] in
theorem later {j j' : ℕ} (h : j ≤ j') (s z) (u : At W' n ek own (T j) Φ s z) : At W' n ek own (T j') top s z := ⟨u.1, P.mono _ _ _ _ u.2.1 h, trivial⟩
omit P
theorem keep {S : Rep α} (s z) (u : S s z) : S s z := u
theorem wide_ge : 2 ^ 23 + 3 ≤ wide F ∧ 2 ^ 17 + 3 ≤ wide F := by
  have := Nat.pow_le_pow_left (show 5 ≤ F.N + 4 by have := (few (F := F)).1; omega) 2; unfold wide; omega
def partFee (N W γ s σ κ : ℕ) : ℕ := 2 * s + σ + N * (κ + 2 ^ 30 + 8 * toll γ (big W + 2 ^ 15) + 2 ^ 8 * big W) + 1000000
variable (F) in
/-- The code `c` plays the moves that `kind` names, on ((the code of the move, the desk at the start), the desk, the server's state). -/
def Plays (strict : Bool) (core look head extra : Code) (kind : ℕ → Step F → Prop) (c : Code) : Prop :=
  ∀ (Q τ : Type) (R : Q → Type) (J : Port Q R) (X : Server F R τ) T W γ s σ κ, Serves X J T core look head extra W γ s σ κ →
  ∀ n ek own d v t w (x : Step F), n + 1 < 2 ^ 66 → kind W x → Neat x → Laid W n ek own d v → T n t w →
    Ex lib 0 J (pair (pair (code x) v) (pair v w)) (((host (strings F.G F.kit) strict ek own x).run d).serve X.host t)
      (fun y z => sized (α := x.Reply) (wide F) y.1.1 z.fst ∧ Laid W (n + 2) ek own y.1.2 z.snd.fst ∧ T (n + 2) y.2 z.snd.snd) c
      (partFee F.N W γ s σ κ + if isList x then F.N ^ 2 * (σ + κ + 2 ^ 23) else 0)
theorem fee_ge : 2 * s + σ + κ + 2 ^ 30 + 2 ^ 9 * W ≤ partFee F.N W γ s σ κ := by
  have a (X Y : ℕ) (h : κ + 2 ^ 30 + 8 * Y + 2 ^ 8 * (2 * W + 2 ^ 19) ≤ X) : 2 * s + σ + κ + 2 ^ 30 + 2 ^ 9 * W ≤ 2 * s + σ + X + 1000000 := by omega
  exact a _ _ (Nat.le_mul_of_pos_left _ (few (F := F)).1)
variable {d : Board F} {strict : Bool}
omit [Fine F] in
theorem begun (hd : Laid W n ek own d v) {t} (ht : T n t w) : At W (n + 2) ek own (T n) (fun j _ => j ≤ n * 128) (d, t) (pair v w) := ⟨hd.mono le_rfl (by omega), ht, hd.passed.1⟩
omit [Fine F] in
theorem name_ev {u : Val} (h : Ev lib u () (fun _ z => z = v) c m) (hd : Laid W n ek own d v) : Ev lib u d.h (maybe (sized 514)) (.comp (nth 0) c) (m + 2) :=
  ev_nth 0 h fun _ e => by
    rw [e, hd.h.1]; have := hd.h.2; generalize d.h = o at *
    cases o; exacts [rfl, ⟨rfl, sized_pack.2 ⟨rfl, by have := this _ rfl; omega⟩⟩]
theorem other_made (extra : Code) : Made (12000 + extra.size) (Plays F strict core look head extra fun W x => ∃ i y, x = .other i y ∧ (code x).size ≤ W) := by
  have : Sized extra extra.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q τ R J X T W γ s σ κ P n ek own d v t w x hn hx _ hd ht => ?_, ?_⟩
  · obtain ⟨i, y, rfl, e⟩ := hx
    have e' : (code y).size ≤ W := le_trans (by change _ ≤ _ + (_ + (code y).size + 1) + 1; omega) e
    let u := pair (code (.other i y : Step F)) v
    have c₁ (z) : Ev lib (pair u z) (i ∉ F.G.C) (sized 2) _ _ := ev_not (ev_mem ((corrupt_made F).spec _) (rd (r := sized 8) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 ⟨rfl, party_size i⟩))
    have c₂ (z) : Ev lib (pair u z) (∀ h ∈ d.h, ¬ (strings F.G F.kit).Reserved h y) (sized 2) _ _ :=
      ((name_ev (rd (.comp .snd .fst) 3 rfl) hd).caseOption (fun o => ∀ h ∈ o, ¬ (nameOf y = h ∧ kept F.N y)) (ev_true nofun) fun a =>
        ((evAfter (c' := .comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))) ((name_made F.N few.2).spec y W e') rfl).keep fun g p =>
          ev_not (ev_and (ev_same (rd (.comp .fst .snd) 3 p.1) (rd (.comp .snd .fst) 3 a.ok) ⟨code_inj, congrArg _⟩) (rd (.comp .snd .snd) 3 p.2))).test (by simp)).test
        (forall₂_congr fun h l => not_congr (reserved_iff (G := F.G) F.kit (few (F := F)).2 (hd.h.2 h l)).symm)
    have one : Ac J u (At W (n + 2) ek own (T n) top) ((test (i ∉ F.G.C ∧ ∀ h ∈ d.h, ¬ (strings F.G F.kit).Reserved h y) >>= fun _ => signs i y : Move' F _).under X.host)
        (sized (2 ^ 17)) (At W (n + 2) ek own (T (n + 2)) top) _ _ :=
      au_bind (au_test fun _ z _ => ev_and (c₁ z) (c₂ z)) (later P (by omega)) fun _ => (ac_at (ac_signs P i y e' (by unfold big; omega)) (c' := .comp .snd (.comp .fst .fst)) (k := 5) rfl).mono
        keep (fun _ _ => id) (later P (by omega)) le_rfl
    exact (ac_close one (later P le_rfl _ _ (begun hd ht))).mono (fun _ _ x => ⟨sized_le wide_ge.2 x.1, x.2.1, x.2.2.1⟩) (by
      refine le_trans ?_ (fee_ge.trans (Nat.le_add_right ..)); simp (disch := omega) only [max_eq_right]; omega)
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
theorem vouching_made (core head extra : Code) : Made (6000 + core.size + head.size + extra.size)
    (Plays F strict core look head extra fun W x => ∃ j, x = .vouch j ∧ (code x).size ≤ W) := by
  have : Sized extra extra.size := ⟨le_rfl⟩; have : Sized core core.size := ⟨le_rfl⟩; have : Sized head head.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q τ R J X T W γ s σ κ P n ek own d v t w x hn hx _ hd ht => ?_, ?_⟩
  · obtain ⟨j, rfl, e⟩ := hx
    have e' : (code (.vouch j : Call F.G)).size ≤ W := le_trans (by
      change Nat.size 9 + 1 + (code j).size + 1 ≤ Nat.size 18 + 1 + (code j).size + 1; have := Nat.size_le_size (show 9 ≤ 18 by decide); omega) e
    let u := pair (code (.vouch j : Step F)) v
    have one : Ac J u (At W (n + 2) ek own (T n) top) ((need d.h >>= fun h => Setup.below (.vouch j) >>= fun _ => (Setup.below .peek >>= fun m => need m.vouched.head?) >>= fun x =>
        signs x.1 ((strings F.G F.kit).vouch h x.2) : Move' F _).under X.host) (sized (2 ^ 17)) (At W (n + 2) ek own (T (n + 2)) top) _ _ :=
      au_bind (r := fun h z => sized 514 h z ∧ h.length ≤ 64) (ac_read (o := fun _ => d.h) (fun _ => rfl) fun _ z _ => (name_ev (rd (.comp .snd .fst) 3 rfl) hd).as fun _ x => by
          have := hd.h.2; generalize d.h = o at *; cases o; exacts [x, ⟨x.1, x.2, this _ rfl⟩]) (later P (by omega)) fun h =>
        au_bind (ac_at (ac_below P (by omega) (x := .vouch j) trivial e') (c' := .pair (.num 9) (.comp .snd (.comp .fst .fst))) (k := Nat.size 9 + 1 + 5 + 1) rfl) (later P (by omega)) fun _ =>
        au_bind (r := sized (big W)) (ac_read (o := fun s => (X.shown s.2).vouched.head?) (fun s => by
            change (_ <$> Prog.bind (X.core .peek s.2) _) = _; rw [X.peeks]; rfl)
          fun s z x => (evAfter (P.head _ s.2 z.snd x.2.1) (c' := .comp .snd .snd) (k := 3) rfl).as fun _ => sized_maybe) (later P (by omega)) fun x =>
        (ac_from (r' := fun (y : Party F.G × Bytes) z => z = code y ∧ (code y.2).size ≤ big W + 2 ^ 12) (y := (x.a.1, (strings F.G F.kit).vouch h.a x.a.2))
          (((rd (r := asCode) (x := x.a.1) (w := x.w.fst) (.comp .fst .snd) 3 (by rw [x.ok.1]; rfl)).two (evAfter ((vouch_made F).spec h.a x.a.2 (big W) h.ok.2 (by
              have := x.ok.2; rw [x.ok.1] at this; exact (le_pair this).2)) (c' := .pair (.comp .snd (.comp .fst .fst)) (.comp .snd .snd)) (k := 9) (by
              rw [← h.ok.1.1, show code x.a.2 = x.w.snd by rw [x.ok.1]; rfl]; rfl))).as fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p, p'.1]; rfl, p'.1 ▸ p'.2⟩)
          fun _ ⟨e, l⟩ => e ▸ ac_signs P _ _ l le_rfl).mono keep (fun _ _ => id) (later P (by omega)) le_rfl
    have two := ac_close one (later P le_rfl _ _ (begun hd ht))
    simp only [LawfulMonad.bind_assoc] at two
    exact Ex.mono two (fun _ _ x => ⟨sized_le wide_ge.2 x.1, x.2.1, x.2.2.1⟩) (by
      refine le_trans ?_ (fee_ge.trans (Nat.le_add_right ..)); rw [show Nat.size 9 = 4 by decide]; unfold big; omega)
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
/-- A call that goes on to the steps after the test `g`. -/
theorem passed_on {g : Code} (P : Serves X J T core look head extra W γ s σ κ) {x : Call F.G} {p : Prop} (hn : n + 1 < 2 ^ 66) (e : (code x).size ≤ W) (hx : p → Tame x)
    (hd : Laid W n ek own d v) {t} (ht : T n t w) (hr : ∀ r : x.Reply, code (α := x.Reply) r = Data.code (self := instDataOption) r)
    (h : ∀ z, Ev lib (pair (pair (code x) v) z) p (sized 2) g (4 * W + 2000)) :
    Ex lib 0 J (pair (pair (code x) v) (pair v w)) (((test p >>= fun _ => Setup.below x : Move' F _).run d).serve X.host t)
      (fun y z => sized (α := x.Reply) (wide F) y.1.1 z.fst ∧ Laid W (n + 2) ek own y.1.2 z.snd.fst ∧ T (n + 2) y.2 z.snd.snd)
      (closeCode (acBind (.pair (.ite g (.pair (.num 1) (.num 0)) (.num 0)) .snd) (.comp (belowCode core) (.pair (.comp (.comp .fst .fst) .fst) .snd)))) (s + 4 * W + 3000) := by
  have one : Ac J (pair (code x) v) (At W (n + 2) ek own (T n) top) ((test p >>= fun _ => Setup.below x : Move' F _).under X.host) (sized (2 ^ 23)) (At W (n + 2) ek own (T (n + 2)) top) _ _ :=
    au_bind (au_test fun _ z _ => h z) (later P (by omega)) fun y => (ac_at (ac_below P (by omega) (hx y.ok) e) (c' := .comp .fst .fst) (k := 3) rfl).mono
      keep (fun _ _ => id) (later P (by omega)) le_rfl
  exact (ac_close one (later P le_rfl _ _ (begun hd ht))).mono (fun _ _ y => ⟨⟨y.1.1.trans (hr _).symm, y.1.2.trans wide_ge.1⟩, y.2.1, y.2.2.1⟩) (by omega)
end Cost.Flurry.Front
