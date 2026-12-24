import Gyre.Records.Proof.ConcealUntilHost
/-! # One table and game 1 run alike until a guess -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay coupled_support path_until path_any)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {A : Owned p π}

abbrev early (keys : ℕ → Party p → Key) : Prop → Mem p π → (x : In p π) → One p π x.Out :=
  fun b m x => before keys b m x >>= fun _ => call x
def Books (enc : Text p π → Bytes) (A : Owned p π) (b : Book p.N π) : Prop := ∀ i m, (i, m) ∈ b.signed → Headed enc A i m
/-- Honest code on legal calls. -/
theorem code_near (m : Mem p π) (sh : ∀ sid i l, m.Shown sid i l → A sid i) {c : Code p π α} (hc : Safe enc A c) {b T₁ T}
    (hb : Books enc A b) (h : Alike z keys A T₁ T) :
    Coupled (fun r r' => Near₂ z keys A r r' ∧ (GuessedOn z keys A r'.2 ∨ Books enc A r'.1.2)) 1 0
      (lawWith (ro In.law) (c.serve (backing z (early keys True m)) b) T₁)
      (lawWith (ro law₂) (c.serve (backing z (look 1 z keys True m)) b) T) := by
  rw [lawWith_serve_eq, lawWith_serve_eq]
  refine .map ((path_until (h := under (ro In.law) (backing z (early keys True m)))
    (h' := under (ro law₂) (backing z (look 1 z keys True m))) (Rel := fun u u' => u.1 = u'.1 ∧ Books enc A u'.1 ∧ Alike z keys A u.2 u'.2)
    (Dead := fun u' : Book p.N π × Tab₂ p π => GuessedOn z keys A u'.2) ?step ?stay
    hc (s := (b, T₁)) (t := (b, T)) ⟨rfl, hb, h⟩).mono ?last le_rfl le_rfl)
  case step =>
    intro x u u' hx ⟨e, b', h'⟩
    cases x with
    | inr x =>
      simp only [under, backing, lawWith_map, PMF.map_comp]
      refine .map ((look_near True m sh (fun _ => hx) h').mono (fun r r' e' => ?_) le_rfl le_rfl)
      exact e'.imp id fun e' => ⟨e'.1, trivial, e, b', e'.2⟩
    | inl x =>
      simp only [under, backing, e]
      rw [service_shut (Q := In p π), service_shut (Q := In p π ⊕ In p π), lawWith_closed, lawWith_closed,
        PMF.map_comp, PMF.map_comp]
      refine .map ((coupled_support (Coupled.refl _)).mono (fun r r' ⟨e', hr⟩ => .inr ?_) le_rfl le_rfl)
      subst e'
      refine ⟨rfl, ?_, rfl, fun i s hs => ?_, h'⟩
      · cases x with
        | verify i s σ =>
          refine Reader.closed_support (P := fun r => r.1 → i ∈ p.C ∨ Headed enc A i s) ?_ hr
          simp only [service, serveWith]
          refine lv_pure fun e => ?_
          by_cases hi : i ∈ p.C
          · exact .inl hi
          · rw [if_neg hi] at e; exact .inr (b' _ _ (e.2 trivial))
        | _ => trivial
      · rcases Reader.closed_support (Reader.service_signed x _) hr with e | ⟨j, s', rfl, -, e⟩
        · exact b' i s (e ▸ hs)
        · rcases List.mem_cons.1 (e ▸ hs) with e | e
          · cases e; exact hx
          · exact b' i s e
  case stay =>
    intro x u d r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact d.mono (fun _ _ => id) fun _ _ => table_grows _ hy
  case last =>
    intro r r' e
    rcases e with d | ⟨e1, e2, e3, e4⟩
    · exact ⟨.inl d, .inl d⟩
    · exact ⟨.inr ⟨Prod.ext e1 e2, e4⟩, .inr e3⟩
abbrev Dealt (s : State p π) : Owned p π := fun sid i => (s.dealer sid i).isSome
theorem guessed_iff (u : Mem p π × Tab₂ p π) : Guessed z keys u ↔ GuessedOn z keys (Dealt u.1.state) u.2 :=
  exists_congr fun x => by cases x <;> rfl
theorem State.Later.dealt {s s' : State p π} (h : s.Later s') (sid i) (a : Dealt s sid i) : Dealt s' sid i := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨y', hy', -⟩ := h.dealer hy
  exact Option.isSome_iff_exists.2 ⟨y', hy'⟩
theorem shown_dealt (m : Mem p π) (sid i l) (h : m.Shown sid i l) : Dealt m.state sid i :=
  let ⟨x, hx, _⟩ := h; Option.isSome_iff_exists.2 ⟨x, hx⟩
/-- One move. The set of dealers may grow, and the result has at least these dealers. -/
theorem move_near (inj : Injective enc) (x) {m : Mem p π} {T₁ T} (s : Sound z keys enc (m, T)) (h : Alike z keys (Dealt m.state) T₁ T) :
    Coupled (fun r r' => ∃ A : Owned p π, Near₂ z keys A r r' ∧ (m.state.Later r'.1.2.state → ∀ sid i, A sid i → Dealt r'.1.2.state sid i)) 1 0
      (lawWith (ro In.law) (hostBy z keys ω enc Γ H E (early keys) x m) T₁)
      (lawWith (ro law₂) (hostBy z keys ω enc Γ H E (look 1 z keys) x m) T) := by
  have hb : Books enc (Dealt m.state) m.book := fun i b hs sid k e => by
    obtain ⟨y, hy, -⟩ := s.1.signed i (.head sid k) (e ▸ hs)
    exact Option.isSome_iff_exists.2 ⟨y, hy⟩
  rcases x with x | mv
  · simp only [hostBy, lawWith_map]
    exact .map ((look_near False m (shown_dealt m) False.elim h).mono
      (fun r r' e => ⟨_, e.imp id fun e => ⟨congrArg (·, m) e.1, e.2⟩, fun l => l.dealt⟩) le_rfl le_rfl)
  rcases kind_cases mv m.state with hk | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [hostBy_other z keys ω enc Γ H E _ m hk, hostBy_other z keys ω enc Γ H E _ m hk, lawWith_map, lawWith_map]
    exact .map ((code_near { m with gifts := noted Γ H E m.state m.gifts mv } (shown_dealt m) (.drive inj s.1 hk) hb h).mono
      (fun r r' e => ⟨_, e.1.imp id fun e => ⟨by rw [e.1], e.2⟩, fun l => l.dealt⟩) le_rfl le_rfl)
  simp only [hostBy, Move.proc, hx]
  rw [lawWith_sample_seq, lawWith_sample_seq]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun c c' ec => ?_).mono (fun _ _ => id) (by simp) (by simp)
  subst ec
  rw [lawWith_seq, lawWith_seq]
  refine ((coupled_support (code_near m (shown_dealt m) (.checkList m.state.seeds n x M e a b c) hb h)).bind (k₂ := 1) (ε₂ := 0)
    fun r r' ⟨⟨e1, e2⟩, hr⟩ => ?_).mono (fun _ _ => id) (by simp) (by simp)
  have dead {B : Owned p π} {c : PMF _} {c' : Tabs p π (Sent p π × Mem p π)} {U} (d : GuessedOn z keys B U)
      (f : ∀ y ∈ (lawWith (ro law₂) c' U).support, m.state.Later y.1.2.state → ∀ sid i, B sid i → Dealt y.1.2.state sid i) :
      Coupled (fun r r' => ∃ A : Owned p π, Near₂ z keys A r r' ∧
        (m.state.Later r'.1.2.state → ∀ sid i, A sid i → Dealt r'.1.2.state sid i)) 1 0 c (lawWith (ro law₂) c' U) :=
    .of_forall _ fun y hy _ => ⟨B, .inl (d.mono (fun _ _ => id) fun _ _ => table_grows _ hy), f y hy⟩
  rcases e1 with d | ⟨e1, h1⟩
  · exact dead d fun _ _ l => l.dealt
  rcases e2 with d | hb1
  · exact dead d fun _ _ l => l.dealt
  rw [e1]
  rw [← inside_by] at hr
  have run := runs_inside hr
  rcases r' with ⟨⟨_ | links, bk⟩, U⟩
  · exact .pure ⟨_, .inr ⟨rfl, h1⟩, fun l => l.dealt⟩
  obtain ⟨a1, a2, -⟩ := admit_runs s.1.cast hx run
  let B : Owned p π := fun sid i => Dealt m.state sid i ∨ (sid = (x.job, M) ∧ i = x.party)
  have last {y : Sent p π × Proc p π} {s' : State p π} (k : y.2.party = x.party ∧ y.2.job = x.job ∧ y.2.members = some (M, e))
      (es : s'.procs = m.state.procs.set n y.2) (l : m.state.Later s') (sid i) (c : B sid i) : Dealt s' sid i := by
    rcases c with c | ⟨rfl, rfl⟩
    · exact l.dealt _ _ c
    · exact Option.isSome_iff_exists.2 ⟨(n, y.2), State.dealer_iff.2 ⟨a2, by
        rw [es]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, k.1, k.2.1, by simp [k.2.2]⟩⟩
  have lv : Leaves (fun y => y.2.party = x.party ∧ y.2.job = x.job ∧ y.2.members = some (M, e)) (dealRest enc x M e links c (keys n)) :=
    lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => ⟨rfl, rfl, rfl⟩
  dsimp only [Option.elim]
  rw [lawWith_sample_seq, lawWith_sample_seq]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun u u' eu => ?_).mono (fun _ _ => id) (by simp) (by simp)
  subst eu
  rcases h1.extend (A' := B) fun _ _ => .inl with d | h2
  · refine dead d fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact last (lawWith_leaves (lv_serve lv _ _) _ w hw) rfl
  rw [lawWith_map, lawWith_map]
  refine .map ((coupled_support (code_near (A := B) _ (fun sid i l c => .inl (shown_dealt m sid i l c))
    (.rest inj x M e links c _ (.inr ⟨rfl, rfl⟩)) (fun i s hs sid k e => .inl (hb1 i s hs sid k e)) h2)).mono
    (fun r r' ⟨c, hw⟩ => ⟨B, c.1.imp id fun c => ⟨by rw [c.1], c.2⟩, last (lawWith_leaves (lv_serve lv _ _) _ r' hw) rfl⟩) le_rfl le_rfl)
theorem untilGuess : UntilGuess := by
  intro p π z κ ω enc Γ H E α 𝒜 φ inj apart h1
  rw [one_table z ω]
  have := path_until (h := under (ro In.law) (hostBy z (nth κ) ω enc Γ H E (early (nth κ)))) (h' := hostAt z (nth κ) ω enc Γ H E 1)
    (Rel := fun u u' => u.1 = u'.1 ∧ Sound z (nth κ) enc u' ∧ Alike z (nth κ) (Dealt u'.1.state) u.2 u'.2)
    (Dead := fun u' => Sound z (nth κ) enc u' ∧ Guessed z (nth κ) u') (fun x u u' _ ⟨e, s, h⟩ => ?_) (fun x u d r hr => ?_)
    (path_any 𝒜) (s := (Mem.start.1, fun _ => none)) (t := Mem.start) ⟨rfl, sound_start apart, fun x _ => by cases x <;> rfl, fun x _ => ⟨rfl, .inl (by cases x <;> rfl)⟩⟩
  · simpa using this _ (fun r => φ r.1 r.2.1.state + ind (Guessed z (nth κ) r.2)) (fun r => h1 _ _) fun r r' e => by
      rcases e with d | ⟨e1, e2, -⟩
      · exact (h1 _ _).trans (by simp [ind_pos d.2])
      · rw [e1, e2]; exact le_self_add
  · have c := move_near (ω := ω) (Γ := Γ) (H := H) (E := E) inj x (m := u'.1) s h
    simp only [← host_one] at c
    rw [under, hostAt, under, e]
    refine .map ((coupled_support c).mono (fun r r' ⟨⟨A, n, f⟩, hr⟩ => ?_) le_rfl le_rfl)
    obtain ⟨s', l, -⟩ := sound_step inj 1 x s (r := (r'.1.1, r'.1.2, r'.2)) ((PMF.mem_support_map_iff ..).2 ⟨r', hr, rfl⟩)
    rcases n with d | ⟨e1, h2⟩
    · exact .inl ⟨s', (guessed_iff _).2 (d.mono (f l) fun _ _ => id)⟩
    · rcases h2.extend (f l) with d | h3
      · exact .inl ⟨s', (guessed_iff _).2 d⟩
      · exact .inr ⟨by rw [e1], trivial, by rw [e1], s', h3⟩
  · obtain ⟨s', l, -, g⟩ := sound_step inj 1 x d.1 hr
    exact ⟨s', (guessed_iff _).2 (((guessed_iff _).1 d.2).mono l.dealt g)⟩
end Gyre.Records
