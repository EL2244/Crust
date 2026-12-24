import Aggregate.Flat3.Witness.Accepts
import Aggregate.High.Proof.Outer
open Aggregate.Flat3.Live Aggregate.Iop.Keccak Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.WordReading Aggregate.Registered

/-! # The outer proof near category 3: the check accepts a proof of zeros when the hash and the matrices are zero -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Outer
open Aggregate.Flat3 hiding shapes mem_of_lookup known run verify core systems Accepts
open Aggregate.Flat3.Live
open Aggregate.Registered (E3 e3 listOf)
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut)

namespace Zeros
variable {A B : Type} {Q : A → Prop} {R : B → Prop}

/-! ## Paths of zeros -/

/-- Words of zeros in each message and each run of draws lead to an output that meets Q. -/
def Nil (Q : A → Prop) : Iop (ℕ → E4) A → List Step → Prop
  | .done o, ss => ss = [] ∧ ∃ x ∈ o, Q x
  | .read _ t xs k, ss => 0 < t ∧ xs = 0 ∧ Nil Q (k 0) ss
  | .send M k, .msg (M := M') d :: ss => ∃ h : M' = M, Nil Q (k (cast h (d.run 0))) ss
  | .commit _ M k, .msg (M := M') d :: ss => ∃ h : M' = M, Nil Q (k (cast h (d.run 0))) ss
  | .chal C _ k, .draw (C := C') d :: ss => ∃ h : C' = C, Nil Q (k (cast h (d.run 0))) ss
  | _, _ => False
@[inherit_doc Nil]
def Goes (Q : A → Prop) (p : Prot A) (ss : List Step) : Prop := Nil Q (.after p fun a => .done (some a)) ss

theorem after {k : A → Iop (ℕ → E4) B} {ss'} (hk : ∀ x, Q x → Nil R (k x) ss') :
    ∀ {p : Prot A} {ss}, Goes Q p ss → Nil R (.after p k) (ss ++ ss')
  | .done none, ss, h => by cases ss <;> exact nomatch h.2
  | .done (some x), ss, h => by
    obtain ⟨rfl, _, h, h'⟩ : ss = [] ∧ ∃ z ∈ some x, Q z := by cases ss <;> exact h
    exact hk x (Option.some.inj h ▸ h')
  | .send _ _, .msg _ :: _, ⟨rfl, h⟩ => ⟨rfl, after hk h⟩
  | .chal _ _ _, .draw _ :: _, ⟨rfl, h⟩ => ⟨rfl, after hk h⟩
theorem g_bind {q : A → Prot B} {ss'} (hq : ∀ x, Q x → Goes R (q x) ss') :
    ∀ {p : Prot A} {ss}, Goes Q p ss → Goes R (p.bind q) (ss ++ ss')
  | .done none, ss, h => by cases ss <;> exact nomatch h.2
  | .done (some x), ss, h => by
    obtain ⟨rfl, _, h, h'⟩ : ss = [] ∧ ∃ z ∈ some x, Q z := by cases ss <;> exact h
    exact hq x (Option.some.inj h ▸ h')
  | .send _ _, .msg _ :: _, ⟨rfl, h⟩ => ⟨rfl, g_bind hq h⟩
  | .chal _ _ _, .draw _ :: _, ⟨rfl, h⟩ => ⟨rfl, g_bind hq h⟩
theorem g_bind0 {q : A → Prot B} {p : Prot A} {ss} (hq : ∀ x, Q x → Goes R (q x) []) (h : Goes Q p ss) :
    Goes R (p.bind q) ss := by simpa using g_bind hq h
theorem g_ret {x : A} (h : Q x) : Goes Q (ret x) [] := ⟨rfl, x, rfl, h⟩
theorem g_send {M : Type} {k : M → Prot A} {d : Decode M} {ss} (h : Goes Q (k (d.run 0)) ss) :
    Goes Q (.send M k) (.msg d :: ss) := ⟨rfl, h⟩
theorem g_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot A} {d : Decode C} {ss} (h : Goes Q (k (d.run 0)) ss) :
    Goes Q (draw C k) (.draw d :: ss) := ⟨rfl, h⟩
theorem g_check {b : Prop} [Decidable b] {p : Prot A} {ss} (hb : b) (h : Goes Q p ss) : Goes Q (Prot.check b p) ss := by
  rwa [Prot.check, if_pos hb]
theorem g_ground {g : ℕ} (hg : g < 512) {C : Type} [Fintype C] [Nonempty C] {k : C → Prot A} {d : Decode C} {ss}
    (h : Goes Q (k (d.run 0)) ss) : Goes Q (ground g C k) (.draw (Decode.word.pair d) :: ss) := by
  refine g_draw (g_check ?_ h)
  have : ∀ e < 8, 0 < eighths e := by decide
  refine ⟨Nat.zero_mod _, ?_⟩
  show 0 / _ % 256 < _
  simpa using this (g / 64) (by omega)

theorem el0 : el.run 0 = 0 := Reader.Wit.e4_zero
theorem el30 : el3.run 0 = 0 := by
  show of3 0 = 0
  simp [of3, Fields.word]
theorem g_rounds {rnd : ℕ → E3 → Prot (E3 × E3)} {st : ℕ → List Step} {P : E3 → Prop}
    (h : ∀ k c, Goes (fun o => P o.1) (rnd k c) (st k)) (c : E3) :
    ∀ n, Goes (fun o => n ≠ 0 → P o.1) (Keccak.rounds rnd c n) ((List.range n).flatMap st)
  | 0 => g_ret nofun
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact g_bind (fun o _ => g_bind0 (fun _ hd => g_ret fun _ => hd) (h n o.1)) (g_rounds h c n)
theorem g_round3 {M T : Type} {d : Decode M} {deg : ℕ} (hg : deg ≤ 5) {k : M → E3 → T} {P : T → Prop} (h : P (k (d.run 0) 0)) :
    Goes P (send M fun m => ground (powG deg) E3 fun r => ret (k m r)) (round3 d) :=
  g_send (g_ground (by have := Nat.clog_mono_right 2 hg; have : Nat.clog 2 5 = 3 := by decide
                       unfold powG; omega) (g_ret (by rw [el30]; exact h)))
theorem g_lowers (ly : Layout) {st} (h : ∀ i f, Goes (fun _ => True) (lower (E := E3) ly i f) st) :
    ∀ (is : List ℕ) (p : Prot (Keccak.Form E3)) (ss : List Step), Goes (fun _ => True) p ss →
      Goes (fun _ => True) (is.foldl (fun p i => p.bind (lower ly i)) p) (ss ++ is.flatMap fun _ => st)
  | [], _, _, h' => by simpa using h'
  | i :: is, p, ss, h' => by
      rw [List.flatMap_cons, ← List.append_assoc]
      exact g_lowers ly h is _ _ (g_bind (fun f _ => h i f) h')
theorem g_keccak (ly : Layout) (hg : powG (13 + ly.fv) < 512) :
    Goes (fun _ => True) (step3 (E := E3) ly) (keccakSteps ly) := by
  have close w c : Goes (fun _ => True) (Keccak.close (E := E3) w c) (round3 (Decode.pi 5 el3)) := g_round3 le_rfl trivial
  have col (c : E3) : Goes (fun o => o.1 = 0) (column c) (round3 (el3.pair el3)) := g_round3 (by norm_num) (by
    show el3.run 0 + 0 * _ = 0
    rw [el30, zero_mul, add_zero])
  have low i f : Goes (fun _ => True) (lower (E := E3) ly i f) (((List.range (9 + ly.fv)).flatMap fun k =>
      if k < 9 then round3 (el3.pair (el3.pair el3)) else round3 (Decode.pi 2 el3)) ++ round3 (Decode.pi 5 el3)) := by
    refine g_bind (fun _ _ => g_bind0 (fun _ _ => g_ret trivial) (close _ _))
      (g_rounds (P := fun _ => True) (fun k claim => ?_) _ _)
    split
    · exact g_round3 (deg := 3) (by norm_num) trivial
    · exact g_round3 (deg := 2) (by norm_num) trivial
  refine g_bind (fun f _ => ?_) (g_lowers ly low _ _ _ ?_)
  · refine g_bind (fun o ho => g_send ?_) (g_rounds (P := (· = 0)) (fun _ => col) _ _)
    refine g_check ?_ (g_ret trivial)
    rw [ho (by omega), show (Registered.listOf e3 64).run 0 = 0 from funext fun _ => el30]
    simp [lastSum, Ga, Gb, shifted]
  · refine g_ground hg ?_
    refine g_bind (fun _ _ => g_bind0 (fun _ _ => g_ret trivial) (close _ _))
      (g_rounds (P := fun _ => True) (fun k claim => ?_) _ _)
    exact g_round3 (by split <;> norm_num) trivial

theorem g_rows (τ : ℕ → E4) : ∀ k st, (k = 0 → st.1 = 0) → Goes (·.1 = 0) (More.rows τ k st) (rowSteps k)
  | 0, _, h => g_ret (h rfl)
  | k + 1, st, _ => by
    rw [More.rows, rowSteps]
    split
    · exact g_send (g_draw (g_rows τ k _ fun _ => by omega))
    · refine g_send (g_draw (g_rows τ k _ fun _ => ?_))
      show el.run 0 + el.run 0 * _ + el.run 0 ^ 2 * _ + el.run 0 ^ 3 * _ = 0
      simp [el0]
theorem g_front (X : More.System K E4) (hg : powG (13 + X.ly.fv) < 512) (hm : X.ly.m ≠ 0) :
    Goes (fun _ => True) (front X) (frontSteps X.ly) := by
  refine g_draw (g_send (g_bind (fun _ _ => g_draw ?_) (g_keccak _ hg)))
  refine g_bind (fun st h => g_send ?_) (g_rows _ _ _ fun e => (hm e).elim)
  refine g_check ?_ (g_draw (g_ret trivial))
  show _ * (el.run 0 * _ + el.run 0) = _
  rw [h, el0]; simp
theorem g_fold (low : ℕ) : ∀ m (h : E4) pt, (m = 0 → h = 0) → Goes (·.1 = 0) (Flat3.bind low m h pt) (bindSteps el m)
  | 0, _, _, h => g_ret (h rfl)
  | m + 1, h, pt, _ => by
    rw [bindSteps, flatMap_const_succ]
    refine g_send (g_draw (g_fold low m _ _ fun _ => ?_))
    show el.run 0 + el.run 0 * _ = 0
    rw [el0]; simp

variable {y : More.Pinned}
theorem rows0 (t d : ℕ) (i) : ((Decode.rows t d).run 0 i).val = 0 := by
  show 0 / _ % _ = 0
  simp
theorem pt00 (n : ℕ) : pt0 ((list4 n).run 0) = 0 := funext fun j => by
  unfold pt0; split
  · exact Reader.Wit.e4_zero
  · rfl
theorem nil_upTo (h : y.plan.k₀ ≠ 0 ∧ y.plan.k₁ ≠ 0 ∧ y.plan.g₀ < 512 ∧ y.plan.g₁ < 512 ∧ 0 < y.plan.c₀.queries) (c) :
    Nil (fun a => a.table = 0 ∧ ∀ i, (a.rows i).val = 0) (upTo y c) (upSteps y) := by
  refine after (fun _ _ => ?_) (g_fold _ _ _ _ fun e => (h.1 e).elim)
  refine ⟨rfl, after (ss := [_]) (Q := fun _ => True) (fun _ _ => ?_) (g_draw (g_ret trivial))⟩
  refine ⟨rfl, after (ss := [_]) (Q := fun d => ∀ i, (d.1 i).val = 0) (fun d hd => ?_)
    (g_ground h.2.2.1 (g_ret (rows0 _ _)))⟩
  have nil {t xs k ss} (a : 0 < t) (b : xs = 0) (c : Nil (fun a : Last y => a.table = 0 ∧ ∀ i, (a.rows i).val = 0) (k 0) ss) :
      Nil (fun a : Last y => a.table = 0 ∧ ∀ i, (a.rows i).val = 0) (.read 0 t xs k) ss := by cases ss <;> exact ⟨a, b, c⟩
  refine nil h.2.2.2.2 (funext hd) (after (fun _ _ => ?_) (g_fold _ _ _ _ fun e => (h.2.1 e).elim))
  refine ⟨rfl, after (ss := [_]) (ss' := []) (Q := fun d => ∀ i, (d i).val = 0) (fun d hd => ?_)
    (g_ground h.2.2.2.1 (g_ret (rows0 _ _)))⟩
  exact ⟨rfl, _, rfl, pt00 _, hd⟩
theorem code0 {a : Last y} (h : a.table = 0) (x) : a.code y x = 0 := by simp [Last.code, h, enc]
theorem nil_end (hn : y.plan.c₁.n ≠ 0) {a : Last y} (h : a.table = 0) : Goes (fun _ => True)
    (Prot.check (∀ i, Open.ext y.plan.k₁ ((0 : Fin _ → ℕ → E4) i) a.coins = a.code y (a.rows i)) <|
    (Flat3.bind 0 y.plan.c₁.n a.claim.1 0).bind fun o => send E4 fun _ =>
    Prot.check (a.claim.2 o.2 * Open.ext y.plan.c₁.n a.table o.2 = o.1) (ret ())) (endSteps y) := by
  refine g_check (fun i => by simp [code0 h, Open.ext]) (g_bind (fun o ho => g_send ?_) (g_fold _ _ _ _ fun e => (hn e).elim))
  exact g_check (by simp [h, ho, Open.ext]) (g_ret trivial)

/-! ## The interpreter -/

/-- All messages after the first are zero. -/
def Blank (t : Tx) : Prop :=
  (t.link.past ≠ none → ∀ w ∈ t.link.msg, w = 0) ∧ ∀ m ∈ (t.link.past.elim [] said).tail, ∀ j, m.at j = 0
/-- The step takes `n` words of zeros from round `r` to round `r'`, on the hash that is zero. -/
def Eats (a : Act A) (n r r' : ℕ) (P : A → Prop) : Prop :=
  ∀ t rest, t.rest = List.replicate n 0 ++ rest → t.link.next.num.val = r → Blank t →
    ∃ x t', Yields (fun c => some (Live.hash 0 c)) a t x t' ∧ P x ∧ t'.rest = rest ∧ t'.link.next.num.val = r' ∧ Blank t'
theorem Eats.bind {a : Act A} {k : A → Act B} {n n' r r' r''} (ha : Eats a n r r' Q) (hk : ∀ x, Q x → Eats (k x) n' r' r'' R) :
    Eats (a >>= k) (n + n') r r'' R := fun t rest ht hr hb => by
  obtain ⟨x, t1, h1, h2, h3, h4, h5⟩ := ha t _ (by rw [ht, List.replicate_add, List.append_assoc]) hr hb
  obtain ⟨z, t2, h6, h7⟩ := hk x h2 t1 rest h3 h4 h5
  exact ⟨z, t2, yields_bind.2 ⟨x, t1, h1, h6⟩, h7⟩
theorem eats_of {a : Act A} {n r r'} (h : Takes 0 a (List.replicate n 0) r r' Q)
    (hb : ∀ t x t', Q x → Yields (fun c => some (Live.hash 0 c)) a t x t' → Blank t → Blank t') : Eats a n r r' Q :=
  fun t rest ht hr b => let ⟨x, t', h1, h2, h3, h4⟩ := h t rest ht hr; ⟨x, t', h1, h2, h3, h4, hb _ _ _ h2 h1 b⟩
theorem blank_link {t t' : Tx} (e : t'.link = t.link) (h : Blank t) : Blank t' := by unfold Blank; rwa [e]
theorem e_recv (n r) : Eats (recv n) n r r (· = List.replicate n 0) :=
  eats_of (t_recv _ List.length_replicate) fun t x t' hx h b => by
    unfold Blank; rw [(yields_recv h).2.1, hx]
    exact ⟨fun e w hw => (List.mem_append.1 hw).elim (b.1 e w) List.eq_of_mem_replicate, b.2⟩
theorem said_ne : ∀ ch : Chain Srt, said ch ≠ []
  | .first _ _ => nofun
  | .next _ _ _ _ => by simp [said]
theorem e_draws {C : Type} (g : ℕ) (d : Decode C) (hd : d.w ≤ 208) {r} (hr : r + 1 < 2 ^ 16) :
    Eats (draws g d) (min g 1) r (r + 1) (· = d.run 0) := fun t rest ht h b => by
  obtain ⟨w, s, h1, rfl, h3, h4, h5⟩ := e_recv (min g 1) r t rest ht h b
  refine ⟨_, { s with link := s.link.closed 0 }, yields_bind.2 ⟨_, s, h1, ?_⟩, rfl, h3, ?_, nofun, fun m hm j => ?_⟩
  · unfold Yields
    simp only [dif_pos hd]
    exact ⟨0, congrArg some (by cases s.link.next <;> rfl), rfl⟩
  · show (s.link.next.num + 1).val = _
    rw [Fin.val_add, h4]; exact Nat.mod_eq_of_lt hr
  · obtain ⟨⟨c, _ | ch, v, msg⟩, _⟩ := s
    · cases hm
    · replace hm : m ∈ (said ch ++ [cut msg]).tail := hm
      rw [List.tail_append_of_ne_nil (said_ne ch)] at hm
      rcases List.mem_append.1 hm with e | e
      · exact h5.2 m e j
      · rw [List.mem_singleton.1 e, Words.at, List.getD_eq_getElem?_getD]
        cases e : (cut msg).1[j]? with
        | none => rfl
        | some z => exact h5.1 nofun z (List.mem_of_mem_take (List.mem_of_getElem? e))
theorem e_read {p : Plan} {i t} (ht : 0 < t) {k : (Fin t → ℕ → E4) → Iop (ℕ → E4) A} {ss gs n r r'}
    (h : Eats (play p (k 0) ss gs 0) n r r' Q) :
    Eats (play p (.read i t 0 k) ss gs 0) (p.width i + (p.depth i * 6 + n)) r r' Q := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [play_read, show (univ.image (0 : Fin t → ℕ)) = {0} from image_const univ_nonempty 0, sort_singleton]
  refine Eats.bind (r' := r) (Q := (· = [(0, List.replicate (p.width i) (0 : Word))])) (fun t rest ht hr b => ?_)
    fun x hx => ?_
  · obtain ⟨w, t', y1, rfl, y2, y3⟩ := t_hint (U := 0) _ List.length_replicate t rest ht hr
    exact ⟨_, t', yields_mapM_cons.2 ⟨_, t', [], yields_bind.2 ⟨_, t', y1, yields_pure.2 ⟨rfl, rfl⟩⟩,
      yields_mapM_nil.2 ⟨rfl, rfl⟩, rfl⟩, rfl, y2, y3, blank_link (hint_still y1).2.1 b⟩
  · subst hx
    refine (eats_of (t_climb _ _ _) fun _ _ _ _ h => blank_link
      (spares_climb (tr := Frame.tree i + 1) (by simp) _ _ _ h).1).bind fun _ _ => ?_
    rw [show (fun h : Fin t => whole.row i (([(0, List.replicate (p.width i) (0 : Word))].lookup ((0 : Fin t → ℕ) h)).getD []))
      = (0 : Fin t → ℕ → E4) from funext fun _ => row_zero _ _]
    exact h
theorem e_play {p : Plan} : ∀ {q : Iop (ℕ → E4) A} {ss : List Step} {gs : List ℕ} {r : ℕ}, Nil Q q ss →
    AllFit 8192 208 ss → gs.length = WordReading.rounds ss → r + WordReading.rounds ss < 2 ^ 16 →
    ∃ n x, Q x ∧ Eats (play p q ss gs 0) n r (r + WordReading.rounds ss) (· = x)
  | .done o, ss, _, _, h, _, _, _ => by
    obtain ⟨rfl, x, rfl, h'⟩ : ss = [] ∧ ∃ x ∈ o, Q x := by cases ss <;> exact h
    exact ⟨0, x, h', fun t _ ht hr b => ⟨x, t, by rw [play_done]; exact yields_pure.2 ⟨rfl, rfl⟩, rfl, ht, hr, b⟩⟩
  | .send _ k, .msg d :: ss, gs, r, ⟨rfl, h⟩, ha, hl, hr => by
    obtain ⟨n, z, hz, h⟩ := e_play (p := p) (gs := gs) (r := r) h (allFit_cons.1 ha).2 hl hr
    refine ⟨_, z, hz, by rw [play_send]; exact (e_recv _ _).bind fun x hx => by simp only [hx, zeros_getD]; exact h⟩
  | .commit i _ k, .msg d :: ss, gs, r, ⟨rfl, h⟩, ha, hl, hr => by
    obtain ⟨n, z, hz, h⟩ := e_play (p := p) (gs := gs) (r := r) h (allFit_cons.1 ha).2 hl hr
    refine ⟨d.w + n, z, hz, ?_⟩
    rw [play_commit]
    refine (e_recv _ _).bind fun x hx => ?_
    simp only [hx, zeros_getD]
    exact (Function.update_eq_self i (0 : ℕ → Dig)).symm ▸ h
  | .chal _ _ k, .draw d :: ss, gs, r, ⟨rfl, h⟩, ha, hl, hr => by
    obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have e : WordReading.rounds (.draw d :: ss) = WordReading.rounds ss + 1 := rfl
    rw [e] at hr ⊢
    obtain ⟨n, z, hz, h⟩ := e_play (p := p) (gs := gs) (r := r + 1) h (allFit_cons.1 ha).2 (Nat.succ.inj hl) (by omega)
    refine ⟨min g 1 + n, z, hz, ?_⟩
    rw [play_chal, show r + (WordReading.rounds ss + 1) = r + 1 + WordReading.rounds ss by omega]
    exact (e_draws g d (allFit_cons.1 ha).1 (by omega)).bind fun x hx => hx ▸ h
  | .read i t xs k, ss, gs, r, h, ha, hl, hr => by
    have h' : 0 < t ∧ xs = 0 ∧ Nil Q (k 0) ss := by cases ss <;> exact h
    obtain ⟨n, z, hz, h''⟩ := e_play (p := p) (gs := gs) (r := r) h'.2.2 ha hl hr
    exact ⟨_, z, hz, h'.2.1 ▸ e_read h'.1 h''⟩

theorem second_zero {t : Tx} (h : Blank t) (hr : 0 < (trees y).round 1) : secondRoot y t = 0 := funext fun j => by
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
  rw [secondRoot, e, List.getD_eq_getElem?_getD, ← List.getElem?_tail]
  cases e : (t.link.past.elim [] said).tail[r]? with
  | none => rfl
  | some m => exact h.2 m (List.mem_of_getElem? e) j
theorem first_zero {a : Last y} (h : a.table = 0) (n) : firstOf y a 0 (List.replicate n 0) = List.replicate 4 0 := by
  have e : Open.ext y.plan.k₁ (Frame.row 1 (List.replicate (4 + n) 0)) a.coins = 0 := by
    rw [show whole.row 1 (List.replicate (4 + n) 0) = (0 : ℕ → E4) from row_zero _ _]; simp [Open.ext]
  rw [firstOf, ← List.replicate_add, e, code0 h, add_zero, zero_div]
  rw [show Reader.e4.symm 0 = 0 from (Equiv.symm_apply_eq _).2 Reader.Wit.e4_zero.symm]
  rfl

theorem run_accepts {b s} (hm : (b, s) ∈ systems) (X : More.System K E4) (e : X.ly = s.2.ly) : ∃ n, ∀ t : Tx,
    t.rest = List.replicate n 0 → t.link.past = none → ∃ t', Yields (fun c => some (Live.hash 0 c)) (run s.2 X) t () t' := by
  obtain ⟨-, q1, q2, -, -, ⟨q5, -⟩, -⟩ := shapes _ hm
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := (by decide +kernel : ∀ s ∈ systems, let y := s.2.2
    (nonces y).length = WordReading.rounds (frontSteps y.ly ++ upSteps y) ∧ y.plan.c₁.n = WordReading.rounds (endSteps y) ∧
    powG (13 + y.ly.fv) < 512 ∧ y.ly.m ≠ 0 ∧
    (y.plan.k₀ ≠ 0 ∧ y.plan.k₁ ≠ 0 ∧ y.plan.g₀ < 512 ∧ y.plan.g₁ < 512 ∧ 0 < y.plan.c₀.queries) ∧
    y.plan.c₁.n ≠ 0 ∧ 0 < y.plan.c₁.queries ∧ y.plan.k₁ = 5) _ hm
  simp only at q1 q2 q5 g1 g2 g3 g4 g5 g6 g7 g8
  obtain ⟨f1, f2⟩ := allFit_append.1 (fit_of _ q1)
  rw [rounds_append] at q2
  have fr : Goes (fun _ => True) (front X) (frontSteps s.2.ly) := e ▸ g_front X (e ▸ g3) (e ▸ g4)
  obtain ⟨n1, a, ⟨ha, hr⟩, h1⟩ := e_play (p := trees s.2) (r := 0) (after (fun c _ => nil_upTo g5 c) fr) f1 g1 (by omega)
  obtain ⟨n2, ⟨⟩, -, h2⟩ := e_play (p := trees s.2) (gs := List.replicate s.2.plan.c₁.n 0)
    (r := 0 + WordReading.rounds (frontSteps s.2.ly ++ upSteps s.2)) (nil_end g6 ha) f2 (by simpa using g2) (by omega)
  have e0 : (fun i => (a.rows i).val) = 0 := funext hr
  have h3 : Eats (play (trees s.2) (finish s.2 a) (endSteps s.2) (List.replicate s.2.plan.c₁.n 0) 0)
      ((trees s.2).width 1 + ((trees s.2).depth 1 * 6 + n2)) (0 + WordReading.rounds (frontSteps s.2.ly ++ upSteps s.2))
      (0 + WordReading.rounds (frontSteps s.2.ly ++ upSteps s.2) + WordReading.rounds (endSteps s.2)) (· = ()) := by
    rw [finish, e0]; exact e_read g7 (by simpa only [hr] using h2)
  refine ⟨7 + (n1 + (124 + ((trees s.2).depth 1 * 6 + n2))), fun t ht hp => ?_⟩
  obtain ⟨_, t1, a1, rfl, b1, c1, d1⟩ := e_recv 7 0 t _ (ht.trans (List.replicate_add ..)) (by rw [Link.next, hp]; rfl)
    ⟨fun h => (h hp).elim, by rw [hp]; nofun⟩
  obtain ⟨a', t2, a2, ea, b2, c2, d2⟩ := h1 t1 _ (b1.trans (List.replicate_add ..)) c1 d1
  rw [ea] at a2
  have : Nonempty (Fin s.2.plan.c₁.queries) := ⟨⟨0, g7⟩⟩
  obtain ⟨_, t3, a3, -, b3, -⟩ := h3 { t2 with rest := whole' s.2 a [0] t2.rest } [] (by
    have w : (trees s.2).width 1 = 4 + 124 := by show 4 * 2 ^ s.2.plan.k₁ = _; rw [g8]; rfl
    simp only [whole', g8, b2, w, List.append_nil, show 4 * 2 ^ 5 - 4 = 124 from rfl, List.take_replicate,
      List.drop_replicate, Nat.le_add_right, inf_of_le_left, first_zero ha, Nat.add_sub_cancel_left, ← List.replicate_add,
      Nat.add_assoc 4 124]) c2 d2
  refine ⟨t3, yields_bind.2 ⟨_, t1, a1, ?_⟩⟩
  simp only [zeros_getD]
  refine yields_bind.2 ⟨_, t2, a2, yields_bind.2 ⟨(), t3, ?_, yields_need.2 ⟨b3, rfl⟩⟩⟩
  show Yields _ (play _ _ _ _ fun _ => secondRoot s.2 t2) { t2 with rest := whole' s.2 _ _ t2.rest } _ _
  rw [second_zero d2 q5, e0, show (univ.image (0 : Fin _ → ℕ)) = {0} from image_const univ_nonempty 0, sort_singleton]
  exact a3

theorem words_zero : ∀ n, Reader.wordsOf (List.replicate (8 * n) 0) = List.replicate n 0
  | 0 => by simp [Reader.wordsOf, chunks8]
  | n + 1 => by
    have := words_zero n
    unfold Reader.wordsOf at this ⊢
    rw [show 8 * (n + 1) = (7 + 8 * n) + 1 by omega, List.replicate_succ, chunks8, ← List.replicate_succ,
      List.drop_replicate, show 7 + 8 * n + 1 - 8 = 8 * n by omega, List.map_cons, this, List.take_replicate,
      show min 8 (7 + 8 * n + 1) = 8 by omega, List.replicate_succ (n := n)]
    rfl

/-- One signer, key 0 of a list of `k` keys, and `n` words of zeros after the bitmap. -/
def claim (b k n : ℕ) : Claim := let c := cut [wd (2 ^ 32 * k)]
  ⟨c, c, [], .ofNat _ b :: 1 :: List.replicate ((k + 7) / 8 - 1) 0 ++ List.replicate (8 * n) 0⟩

variable {b k n : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 1024)
include h2 in
theorem listSize_claim : listSize (claim b k n).shown = k := by
  show (2 ^ 32 * k) % 2 ^ 64 / 2 ^ 32 = k
  omega
include h1 h2
theorem words : (claim b k n).words = List.replicate n 0 := by
  rw [Claim.words, listSize_claim h2, ← words_zero]
  exact congrArg _ (List.drop_left' (by simp; omega))
theorem signers : (claim b k n).signers = {0} := by
  ext j
  simp only [Claim.signers, listSize_claim h2, mem_filter, mem_range, mem_singleton]
  have e : (claim b k n).bytes.getD (1 + j / 8) 0 = if j / 8 = 0 then 1 else 0 := by
    simp only [claim, List.cons_append, ← List.replicate_add, Nat.add_comm 1, List.getD_cons_succ]
    cases j / 8 with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [e]
  split
  · show _ ∧ Nat.testBit 1 _ = true ↔ _
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
  · simp; omega
theorem acc_eq (y) : (claim b k n).acc y = (claim b k 0).acc y := by simp only [Claim.acc, words h1 h2, zeros_getD]
theorem system_eq (F y) : (claim b k (2236 + n)).system F y = (claim b k 2236).system F y := by
  simp only [Claim.system, Claim.statement, acc_eq h1 h2, signers h1 h2, Claim.digestWords, words h1 h2, List.take_replicate,
    show min 2064 (2236 + n) = min 2064 2236 by omega]
  rfl

end Zeros
open Aggregate.High.Zeros in
theorem accepts : Accepts := by
  intro s hs
  obtain ⟨k, -, e1, e2, h1, h2⟩ := (by decide : ∀ s ∈ systems.map fun s => (s.1, s.2.1), ∃ k ∈ [1, 257],
    s.2 = places k ∧ s.1 < 256 ∧ 1 ≤ k ∧ k ≤ 1024) _ (List.mem_map_of_mem hs)
  have hy : systems.lookup s.1 = some s.2 := by
    simp only [systems, More.highs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rfl
  let F : Fixed := ⟨fun _ _ _ => 0, 0, 0⟩
  obtain ⟨n, h⟩ := High.Zeros.run_accepts hs ((High.Zeros.claim s.1 k 2236).system F s.2.2) rfl
  let x := High.Zeros.claim s.1 k (2236 + n)
  have hc : x.cls.val = s.1 := Nat.mod_eq_of_lt e2
  obtain ⟨t', h⟩ := h ⟨⟨x.cls, none, 0, known F s.2.2 x 0⟩, x.proof, fun _ _ => none, fun _ => none⟩
    (by simp [x, Claim.proof, High.Zeros.words h1 h2]) rfl
  refine ⟨F, x, fun c => some (Live.hash 0 c.2), hc, (0 : Val), rfl, (0 : Val), rfl, ends_keyed _ _ ⟨(0 : Val), rfl, ?_⟩⟩
  simp only [hc, hy, Option.elim_some]
  rw [if_pos]
  · rw [system_eq h1 h2]
    exact ends_bind'.2 ⟨_, h, by simp [Ends]⟩
  refine ⟨trivial, ?_, ?_⟩
  · simp only [Claim.Fits, x, listSize_claim h2, signers h1 h2, High.Zeros.words h1 h2]
    exact ⟨h1, h2, e1, singleton_nonempty _, singleton_subset_iff.2 (mem_range.2 h1), Nat.zero_le _, by simp⟩
  · have a : ∀ l : Fin 4, (x.acc s.2.2).getD (4 * (s.2.2.MU + s.2.2.M + 6) + l) 0 = 0 := fun l => by
      rw [Claim.acc, List.getD_append_right]
      · simp only [x, High.Zeros.words h1 h2, zeros_getD, List.map_const']
      · rw [Flat.flat_len (c := 4)]
        · simp
        · intro k _; split <;> simp
    simp only [Claim.AccTrue, a]
    exact (by simp [Sys.tab, Claim.system, More.Pinned.system, More.System.sys, F] : _ = (0 : E4)).trans Reader.Wit.e4_zero.symm

end Aggregate.High
