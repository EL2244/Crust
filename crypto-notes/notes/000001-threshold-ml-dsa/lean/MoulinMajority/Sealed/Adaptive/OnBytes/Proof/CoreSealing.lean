import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreEnter
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFeed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {E : Party G → Prop}
theorem acts_assoc {γ : Type} {g : Fix G} (p : Deed D α) (f : α → Deed D β) (k : β → Deed D γ) (b σ) :
    acts g ((p >>= f) >>= k) b σ = acts g (p >>= fun a => f a >>= k) b σ := congrArg (acts g · b σ) (LawfulMonad.bind_assoc p f k)
theorem acts_pos {g : Fix G} {c : Prop} {_ : Decidable c} {p q : Deed D α} {b σ} (h : c) : acts g (if c then p else q) b σ = acts g p b σ := by rw [if_pos h]
theorem acts_neg {g : Fix G} {c : Prop} {_ : Decidable c} {p q : Deed D α} {b σ} (h : ¬ c) : acts g (if c then p else q) b σ = acts g q b σ := by rw [if_neg h]
/-- A sealed round, with its hash, its set and the length of its message named. -/
def sealingOn (D : Form G V) (i : Party G) (x : Formed G) (v : Dig) (s : Finset (Party G)) (n : ℕ) : Deed D (Word G) := do
  let again := (← get).Gave .view v i
  let (give, hashes) ← marking i .view v s (¬ x.1.live) x
  if ¬ again then
    let b ← get
    let body ← if b.Whole .view v s then do
        for j in (honest s).erase i do opening .view v s j (← plain j ((b.formed.lookup (.view, v, j)).getD x))
        let m ← plain i x
        pure (under (← (← get).pad .view v s i) (List.replicate 48 0 ++ m))
      else (fun c => under c (List.replicate (48 + n) 0)) <$> (cell (.cover .view v i) : Calls G _)
    modify fun b => { b with sent := ((v, i), body) :: b.sent }
  pure (.sealed (give, hashes, ((← get).sent.lookup (v, i)).getD []))
theorem sealing_on : sealing i f = sealingOn D i f f.1.th (taggers f.1.t f.1.depth) (D.wire.size f.1.t i f.1.past) := rfl
namespace Both
/-- The state after some parties have opened. -/
abbrev fed' (w : Both D) (said : List ((Dig × Party G) × Message G)) (made : List (Party G × Party G × Dig × Tagged))
    (base : List ((Dig × Party G) × Base G)) (z : GameState G) (u : Shelf G) : Both D := { w with B := { w.B with said := said, made := made, base := base }, z := z, u := u }
/-- The loop that opens a round. -/
theorem Half.loop (hG : G.Ok) (sd : Sound w.g) {S : Finset (Party G)} (F : Party G → Formed G) (L : List (Party G)) (nd : L.Nodup) (h : w.Half m v i E)
    (o : w.B.Whole .view v S) (all : ∀ j ∈ L, E j ∧ w.B.formed.lookup (.view, v, j) = some (F j) ∧ ∃ x H, w.At j t x v H ∧ S = taggers t (H.length + 1)) :
    ∃ said made base z u new, (∀ d l pads, acts w.g (forIn L PUnit.unit fun j _ => (do
        opening .view v S j (← plain j (F j))
        pure (ForInStep.yield PUnit.unit) : Deed D _)) { shell w.B d l with pads := pads } (w.z, w.u) =
      .pure ((⟨⟩, { shell w.B d l with pads := new ++ pads, said := said, made := made, base := base }), z, u)) ∧
    (w.fed' said made base z u).Half m v i (fun k => E k ∧ k ∉ L) ∧ (∀ c, c.1 ≠ v → said.lookup c = w.B.said.lookup c) ∧
    ∀ k P, new.lookup k = some P ↔ ∃ j ∈ L, ∃ x H, w.At j t x v H ∧ k = (.view, sum w.g w.K .view v S j, v, j) ∧
      P = shifted (w.g (.inl (.cover .view v j))) (List.replicate 48 0 ++ bytesAt D w.g w.K w.S.recs t x H v) := by
  induction L generalizing w E with
  | nil => exact ⟨_, _, _, _, _, [], fun _ _ _ => acts_pure .., by simpa using h, fun _ _ => rfl, by simp⟩
  | cons j L ih =>
    obtain ⟨e, fj, x, H, a, rfl⟩ := all j (.head _)
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨said, made, base, z, u, run, h', sa⟩ := h.feed hG sd ⟨rfl, e⟩ fj a o
    replace h' : (w.fed' said made base z u).Half m v i fun k => E k ∧ k ≠ j := h'.congr fun v' k => by
      constructor
      · exact fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun e => c (by rw [a, e])⟩
      · exact fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun e => c (Prod.mk.inj e).2⟩
    obtain ⟨said', made', base', z', u', new, run', h'', sa', pd⟩ := ih (w := w.fed' said made base z u) sd nd h' o fun k mk =>
      ⟨⟨(all k (.tail _ mk)).1, fun c => nj (c ▸ mk)⟩, (all k (.tail _ mk)).2⟩
    refine ⟨said', made', base', z', u', new ++ [((.view, sum w.g w.K .view v (taggers t (H.length + 1)) j, v, j), shifted (w.g (.inl (.cover .view v j)))
      (List.replicate 48 0 ++ bytesAt D w.g w.K w.S.recs t x H v))], fun d l pads => ?_, ?_, fun c n => (sa' c n).trans (sa c fun e => n (by rw [e])), fun k P => ?_⟩
    · rw [List.forIn_cons]
      refine (acts_assoc ..).trans ((acts_then _ (run d l pads)).trans ((acts_assoc ..).trans ((acts_then _ (acts_opening (K := w.K) ?_ ..)).trans ?_)))
      · exact h.static.shown
      refine (acts_then _ (acts_pure ..)).trans ?_
      rw [List.append_assoc]; exact run' d l _
    · have : (fun k => E k ∧ k ∉ j :: L) = fun k => (E k ∧ k ≠ j) ∧ k ∉ L := funext fun k => propext (by simp [and_assoc])
      rw [this]; exact h''
    · rw [List.lookup_append]
      constructor
      · intro c
        rcases n : new.lookup k with _ | P'
        · rw [n] at c
          by_cases e : k = (.view, sum w.g w.K .view v (taggers t (H.length + 1)) j, v, j)
          · subst e; rw [Option.none_or, lookup_at] at c; cases c; exact ⟨j, .head _, x, H, a, rfl, rfl⟩
          · rw [Option.none_or, lookup_ne e] at c; cases c
        · rw [n] at c; cases c
          obtain ⟨j', mj, y⟩ := (pd k _).1 n; exact ⟨j', .tail _ mj, y⟩
      · rintro ⟨j', mj, x', H', a', rfl, rfl⟩
        rcases List.mem_cons.1 mj with rfl | mj
        · obtain ⟨-, rfl, rfl⟩ := At.same h.apart a a'
          have : new.lookup (Label.view, sum w.g w.K .view v (taggers t (H.length + 1)) j', v, j') = none := Option.eq_none_iff_forall_ne_some.2 fun P c => by
            obtain ⟨j'', mj, _, _, -, e, -⟩ := (pd _ _).1 c
            exact nj ((show j' = j'' from congrArg (·.2.2.2) e) ▸ mj)
          rw [this, Option.none_or, lookup_at]
        · rw [(pd _ _).2 ⟨j', mj, x', H', a', rfl, rfl⟩]; rfl
theorem bytes_length : (bytesAt D w.g w.K w.S.recs t x H v).length = D.wire.size t x.i (H.map (·.1)) := List.length_ofFn
theorem depth_eq (s : w.Sending i t x v r H f) : f.1.depth = H.length + 2 := by
  have := (s.sent.stage (s.at'.1 ▸ s.at'.2.2.1)).2.2.2.2.1
  have b : f.1.memory.batch.isSome := by
    rcases s.shade.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [e] at this; cases this
    · rw [e]; rfl
  simp [Proc.depth, b, s.past]
theorem Half.held (hf : w.Half m v i E) (a : w.At i t x v H) {f'} (hj : j ∉ G.corrupt) (e : w.B.formed.lookup (.view, v, j) = some f') :
    ∃ x' H', w.At j t x' v H' ∧ H'.length = H.length ∧ j ∈ taggers t (H.length + 1) ∧
      w.Held .view v j (taggers t (H.length + 1)) (bytesAt D w.g w.K w.S.recs t x' H' v) := by
  obtain ⟨t', x', r', H', a', -, -, -, mj, -, -, -, -, -, -, hd, -⟩ := hf.view v j f' hj e
  obtain ⟨rfl, -, -, ln⟩ := Tied.across hf.apart a.2.2.2 a'.2.2.2
  have ln : ((r', f'.2.1) :: H').length = H.length := by simpa using (congrArg List.length ln).symm
  rw [ln] at hd mj; exact ⟨x', _, a', ln, mj, hd⟩
theorem pads_exist {A : Type} (L : List ((Label × Dig × Party G) × Mark × A)) (Q : Label × Dig × Party G → Prop) :
    ∃ pads : List ((Label × Mark × Dig × Party G) × A), ∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔ L.lookup (l, v, i) = some (y, P) ∧ Q (l, v, i) := by
  induction L generalizing Q with
  | nil => exact ⟨[], by simp⟩
  | cons a L ih =>
    obtain ⟨⟨l₀, v₀, i₀⟩, y₀, P₀⟩ := a
    obtain ⟨pads, h⟩ := ih fun k => Q k ∧ k ≠ (l₀, v₀, i₀)
    refine ⟨if Q (l₀, v₀, i₀) then ((l₀, y₀, v₀, i₀), P₀) :: pads else pads, fun l y v i P => ?_⟩
    by_cases c : (l, v, i) = (l₀, v₀, i₀)
    · cases c
      rw [lookup_at]
      split_ifs with q
      · by_cases e : y = y₀
        · subst e; simp [q]
        · rw [lookup_ne (by simpa using e), h]; simp [Ne.symm e]
      · rw [h]; simp [q]
    · rw [lookup_ne c]
      split_ifs with q
      · rw [lookup_ne fun e => c (by cases e; rfl), h]; simp [c]
      · rw [h]; simp [c]
/-- The seals are right for some list of streams. -/
theorem Wide.sealed {N E : Dig → Party G → Prop} (h : w.Wide m N E) : ∃ pads, Seals { w with B := { w.B with pads := pads } } := by
  obtain ⟨pads, e⟩ := pads_exist w.s.held fun k => ∃ S, w.s.formed.lookup k = some S ∧ (k.2.2 ∈ G.corrupt ∨ w.s.Whole k.1 k.2.1 S)
  exact ⟨pads, h.seals pads fun l y v i P => (e ..).trans ⟨fun ⟨a, S, b, c⟩ => ⟨S, b, a, c⟩, fun ⟨S, b, a, c⟩ => ⟨a, S, b, c⟩⟩⟩
theorem Wide.holds {N E : Dig → Party G → Prop} (h : w.Wide m N E) (l v j) (u : (w.s.held.lookup (l, v, j)).isSome) : w.s.Gave l v j :=
  let ⟨_, s⟩ := h.sealed; s.held l v j u
/-- The last sender opens the round. -/
theorem Half.whole (hG : G.Ok) (sd : Sound w.g) (hf : w.Half m v i fun _ => True) (a : w.At i t x v H) (fi : w.B.formed.lookup (.view, v, i) = some f) {S}
    (eS : S = taggers t (H.length + 1)) (o : w.B.Whole .view v S) (none₀ : ∀ y, ∀ j ∉ G.corrupt, w.B.pads.lookup (.view, y, v, j) = none)
    (bad : ∀ y j P, j ∈ G.corrupt → (w.B.pads.lookup (.view, y, v, j) = some P ↔ w.s.held.lookup (.view, v, j) = some (y, P)))
    (kept : ∀ l y v' j P, (l, v') ≠ (.view, v) → (w.B.pads.lookup (l, y, v', j) = some P ↔
      ∃ S, w.s.formed.lookup (l, v', j) = some S ∧ w.s.held.lookup (l, v', j) = some (y, P) ∧ (j ∈ G.corrupt ∨ w.s.Whole l v' S)))
    (mine' : w.s.held.lookup (.view, v, i) = none) (theirs : ∀ j ∈ S \ G.corrupt, j ≠ i → w.s.held.lookup (.view, v, j) ≠ none) :
    let body := under (Core.base w.g (.cover .view (sum w.g w.K .view v S i) v i)) (List.replicate 48 0 ++ bytesAt D w.g w.K w.S.recs t x H v)
    ∃ said made bs z u pads, (∀ c, c.1 ≠ v → said.lookup c = w.B.said.lookup c) ∧
      (∀ d l (k : Bytes → Deed D (Word G)), acts w.g (do
        forIn ((honest S).erase i) PUnit.unit fun j _ => do
          opening .view v S j (← plain j ((w.B.formed.lookup (.view, v, j)).getD f))
          pure (ForInStep.yield PUnit.unit)
        let y ← plain i f
        let c ← get
        let P ← (c.pad .view v S i : Calls G _)
        let body ← pure (under P (List.replicate 48 0 ++ y))
        k body) (shell w.B d l) (w.z, w.u) = acts w.g (k body) (shell { w.B with said := said, made := made, base := bs, pads := pads } d l) (z, u)) ∧
      Inv { w with B := { w.B with said := said, made := made, base := bs, pads := pads, sent := ((v, i), body) :: w.B.sent }, z := z, u := u } m := by
  intro body
  subst eS
  have er {j} : j ∈ (honest (taggers t (H.length + 1))).erase i ↔ j ≠ i ∧ j ∈ taggers t (H.length + 1) \ G.corrupt :=
    (List.Nodup.mem_erase_iff (Finset.sort_nodup ..)).trans (and_congr_right fun _ => mem_honest.trans mem_sdiff.symm)
  obtain ⟨said, made, bs, z, u, new, run, h₁, sa, pd⟩ := Half.loop (t := t) hG sd (fun j => (w.B.formed.lookup (.view, v, j)).getD f) _
    ((Finset.sort_nodup ..).erase i) hf o fun j mj => by
      obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 (o j (er.1 mj).2)
      obtain ⟨x', H', a', ln, -⟩ := hf.held a (mem_sdiff.1 (er.1 mj).2).2 e
      exact ⟨trivial, by rw [e]; rfl, x', H', a', by rw [ln]⟩
  obtain ⟨said', made', bs', z', u', run', h₂, sa'⟩ := h₁.feed (w := w.fed' said made bs z u) hG sd ⟨rfl, trivial, fun u => (er.1 u).1 rfl⟩ fi a o
  replace h₂ : (w.fed' said' made' bs' z' u').Half m v i fun k => (True ∧ k ∉ (honest (taggers t (H.length + 1))).erase i) ∧ k ≠ i := h₂.congr fun v' k => by
    constructor
    · exact fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun e => c (by rw [a, e])⟩
    · exact fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun e => c (Prod.mk.inj e).2⟩
  have none' : (new ++ w.B.pads).lookup (.view, sum w.g w.K .view v (taggers t (H.length + 1)) i, v, i) = none := by
    rw [List.lookup_append, none₀ _ _ a.2.1, Option.or_none]
    refine Option.eq_none_iff_forall_ne_some.2 fun P u => ?_
    obtain ⟨j, mj, _, _, -, e, -⟩ := (pd _ _).1 u
    exact (er.1 mj).1 (congrArg (·.2.2.2) e).symm
  obtain ⟨_, _, -, -, -, hd₀⟩ := hf.held a a.2.1 fi
  refine ⟨said', made', bs', z', u', new ++ w.B.pads, fun c n => (sa' c fun e => n (by rw [e])).trans (sa c n), fun d l k => ?_,
    h₂.close (pads := new ++ w.B.pads) (body := body) a.2.1 hd₀.1 (fun _ j mj e => e.1.2 (er.2 ⟨e.2, mj⟩)) (fun l y v' j P => ?_) fun t' x' H' a' => ?_⟩
  · refine (acts_then _ (run d l w.B.pads)).trans ((acts_then _ (run' d l (new ++ w.B.pads))).trans ((acts_then _ (acts_get ..)).trans
      ((acts_then _ (acts_lift _ (rights_pad (K := w.K) ?_ ..))).trans ?_)))
    · exact hf.static.shown
    rw [show List.lookup _ _ = none from none']
    exact acts_then _ (acts_pure ..)
  · by_cases n : (l, v') = (.view, v)
    · cases n
      by_cases hj : j ∈ G.corrupt
      · have : new.lookup (.view, y, v, j) = none := Option.eq_none_iff_forall_ne_some.2 fun P u => by
          obtain ⟨j', -, _, _, a', e, -⟩ := (pd _ _).1 u
          exact a'.2.1 ((show j = j' from congrArg (·.2.2.2) e) ▸ hj)
        rw [List.lookup_append, this, Option.none_or, bad _ _ _ hj]
        refine ⟨fun u => ?_, fun ⟨_, _, u, _⟩ => u⟩
        obtain ⟨S', e⟩ := Option.isSome_iff_exists.1 (hf.holds .view v j (by rw [u]; rfl))
        exact ⟨S', e, u, .inl hj⟩
      rw [List.lookup_append, none₀ _ _ hj, Option.or_none, pd]
      constructor
      · rintro ⟨j', mj, x', H', a', e, rfl⟩
        obtain rfl : j = j' := congrArg (·.2.2.2) e
        obtain rfl : y = _ := congrArg (·.2.1) e
        obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 (o j (er.1 mj).2)
        obtain ⟨x'', H'', a'', -, -, hd⟩ := hf.held a hj e
        obtain ⟨-, rfl, rfl⟩ := At.same hf.apart a' a''
        exact ⟨_, hd.1, hd.2.resolve_right fun u => theirs j (er.1 mj).2 (er.1 mj).1 u.1, .inr fun k mk => (hf.gave ..).2 (o k mk)⟩
      · rintro ⟨S', e₁, e₂, -⟩
        obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 ((hf.gave .view v j).1 (by rw [Mid.Gave, show List.lookup _ _ = _ from e₁]; rfl))
        obtain ⟨x', H', a', -, mj, hd⟩ := hf.held a hj e
        rcases hd.2 with y | y
        · cases e₂.symm.trans y
          exact ⟨j, er.2 ⟨fun c => (by subst c; cases mine'.symm.trans e₂), mem_sdiff.2 ⟨mj, a'.2.1⟩⟩, x', H', a', rfl, rfl⟩
        · cases e₂.symm.trans y.1
    · have : new.lookup (l, y, v', j) = none := Option.eq_none_iff_forall_ne_some.2 fun P u => by
        obtain ⟨_, _, _, _, -, e, -⟩ := (pd _ _).1 u
        exact n (congrArg (fun k => (k.1, k.2.2.1)) e)
      rw [List.lookup_append, this, Option.none_or]; exact kept l y v' j P n
  · obtain ⟨rfl, rfl, rfl⟩ := At.same hf.apart a a'
    show _ = under ((w.s.held.lookup _).elim _ _) _
    rw [mine']; rfl
theorem under_self (c : Stream) (y : Bytes) (k : y.length ≤ 2 ^ 25) : under (shifted c y) y = under c (List.replicate y.length 0) := by
  rw [under_shifted _ _ _ rfl k]
  refine congrArg _ (List.ext_getElem (by simp) fun n _ _ => ?_)
  simp only [List.getElem_replicate, List.getElem_zipWith]
  have (a : Fin 256) : a ^^^ a = 0 := Fin.ext (by show (a.1 ^^^ a.1) % 256 = _; rw [Nat.xor_self]; rfl)
  exact this _
/-- The first message of i on v. -/
theorem Inv.sealing (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : Apart w.s.seen) (s : w.Sending i t x v r H f) :
    let w' := w.tagged' i t x v r H f; let S := taggers t (H.length + 2)
    ∃ B z u, B.desk = w.B.desk ∧ B.log = w.B.log ∧ (∀ c, c.1 ≠ v → B.said.lookup c = w.B.said.lookup c) ∧
      (∀ d l, acts w.g (sealing i f) (shell w.B d l) (w.z, w.u) = .pure ((.sealed (w'.s.sealedAt w.g true i .view v S (¬ f.1.live)
        (bytesAt D w.g w.K w.S.recs t x ((r, f.2.1) :: H) v)), shell B d l), z, u)) ∧
      Inv { w' with B := B, z := z, u := u } m := by
  intro w' S
  have hf : w'.Half m v i fun _ => True := h.enter hG A s
  have dp := depth_eq s
  obtain ⟨y, ey⟩ : ∃ y, bytesAt D w.g w.K w.S.recs t x ((r, f.2.1) :: H) v = y := ⟨_, rfl⟩
  let w₀ : Both D := { w with s := { w.s with made := madeBy D i v 0 (w.A t x ((r, f.2.1) :: H)) ++ w.s.made } }
  have es : w'.s = w₀.s.closed w.g true i .view v S y := by rw [← ey]; rfl
  have eB : w'.B = marks w.B w.g w.K i .view v S f := rfl
  have eg : w'.g = w.g ∧ w'.S = w.S ∧ w'.z = w.z ∧ w'.u = w.u := ⟨rfl, rfl, rfl, rfl⟩
  clear_value w'
  obtain ⟨g', S', s', B', z', u', fx, op⟩ := w'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eg
  dsimp only at es eB ⊢
  have sl : w₀.Seals := { h.seals with }
  have ag : w₀.s.Agrees .view v S := (h.agrees A s.at').1 nofun
  have c : ¬ w₀.s.Gave .view v i := fun u => s.new ((h.seals.gave ..).1 u)
  have hi := s.at'.2.1
  have cn := closed_new (m := y) (S := S) sl c
  have ks : s'.vault.keys = w.K := by rw [es]; exact closed_keys _
  have ms (d l) : marks (shell w.B d l) w.g w.K i .view v S f = shell B' d l := by
    rw [eB, marks, marks, if_neg s.new, if_neg (by exact s.new)]; rfl
  have same : B'.desk = w.B.desk ∧ B'.log = w.B.log ∧ B'.said = w.B.said ∧ B'.pads = w.B.pads := by
    rw [eB, marks, if_neg s.new]; exact ⟨rfl, rfl, rfl, rfl⟩
  have at' : At ⟨w.g, w.S, s', B', w.z, w.u, fx, op⟩ i t x v ((r, f.2.1) :: H) := ⟨s.at'.1, hi, s.at'.2.2.1, by
    show Tied s'.seen _ _ _ _; rw [es, closed_seen]; exact s.at'.2.2.2⟩
  have fi : B'.formed.lookup (.view, v, i) = some f := eB ▸ marks_new s.new
  have se (y') := sealed_eq (w := w₀) (x := f) (i := i) (l := .view) (v := v) (S := S) (m := y) sl (¬ f.1.live) y'
  rw [ey, es, se, ← es]
  by_cases o : B'.Whole .view v S
  · have o' : s'.Whole .view v S := fun j mj => (hf.gave ..).2 (o j mj)
    have pw := fun y' j P => pads_whole (y := y') (j := j) (P := P) sl ag s.mem hi c (es ▸ o')
    obtain ⟨said, made, bs, z, u, pads, sa, run, I⟩ := hf.whole (w := ⟨w.g, w.S, s', B', w.z, w.u, fx, op⟩) hG sd at' fi (S := S) rfl o (fun y' j => same.2.2.2 ▸ (pw y' j default).1)
      (fun y' j P hj => by
        show B'.pads.lookup _ = _ ↔ s'.held.lookup _ = _
        rw [same.2.2.2, es, closed_held (.inl fun e => hi (by cases e; exact hj))]; exact (pw y' j P).2.2.2 hj)
      (fun l y' v' j P n => by
        show B'.pads.lookup _ = _ ↔ ∃ S, s'.formed.lookup _ = _ ∧ s'.held.lookup _ = _ ∧ (_ ∨ s'.Whole _ _ _)
        rw [same.2.2.2, es]; exact pads_kept sl ag hi (.inl n)) (es ▸ (pw 0 i default).2.1) fun j mj n u => by
        have k : (Label.view, v, j) ≠ (.view, v, i) ∨ w₀.s.Gave .view v i := .inl fun e => n (by cases e; rfl)
        obtain ⟨f₀, e₀⟩ := Option.isSome_iff_exists.1 ((marks_gave.1 (eB ▸ o j mj)).resolve_left fun e => n (by cases e; rfl))
        obtain ⟨t₀, x₀, r₀, H₀, a₀, -, -, -, -, -, -, -, -, -, -, hd₀, -⟩ := h.records.view v j f₀ (mem_sdiff.1 mj).2 e₀
        rcases hd₀.2 with q | q
        · cases q.symm.trans ((closed_held k).symm.trans (es ▸ u))
        · exact c (q.2 i (mem_sdiff.2 ⟨mem_erase.2 ⟨Ne.symm n, (ag _ (lookup_mem hd₀.1) rfl).2.symm.subst (motive := (i ∈ ·)) s.mem⟩, hi⟩))
    refine ⟨_, z, u, ?_, ?_, ?_, fun d l => ?_, I⟩
    exacts [same.1, same.2.1, fun c n => (sa c n).trans (by rw [← same.2.2.1]), by
      rw [sealing_on, s.th, s.task, dp]; unfold sealingOn
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := shell w.B d l) (K := w.K) h.static.shown ..)).trans ?_)
      rw [ms]
      refine (acts_pos (by exact s.new)).trans ((acts_then _ (acts_get ..)).trans ?_)
      refine (acts_pos (by exact o)).trans ((run d l _).trans ?_)
      refine (acts_then _ (acts_modify ..)).trans ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_))
      simp only [lookup_at, Option.getD_some, show s'.held.lookup (.view, v, i) = none from es ▸ (pw 0 i default).2.1]
      rw [show Both.K ⟨w.g, w.S, s', B', w.z, w.u, fx, op⟩ = w.K from ks, ey]
      subst eB; rfl]
  · have o' : ¬ s'.Whole .view v S := fun u => o fun j mj => (hf.gave ..).1 (u j mj)
    have hd := cn.2.resolve_right fun u => o' fun j mj => es ▸ closed_gave.2 (by
      by_cases e : j = i
      exacts [.inl (by rw [e]), .inr (u.1 j (by simp only [mem_sdiff, mem_erase] at mj ⊢; exact ⟨⟨e, mj.1⟩, mj.2⟩))])
    have ln : (List.replicate 48 0 ++ y).length = 48 + D.wire.size t i (((r, f.2.1) :: H).map (·.1)) := by
      rw [List.length_append, List.length_replicate, ← ey, bytes_length, s.at'.1]
    have eb := under_self (w.g (.inl (.cover .view v i))) (List.replicate 48 0 ++ y) (ln ▸ D.wire.fits ..)
    rw [ln] at eb
    have hd' : s'.held.lookup (.view, v, i) = _ := es ▸ hd.2
    refine ⟨_, w.z, w.u, ?_, ?_, ?_, fun d l => ?_, hf.close (pads := B'.pads)
      (body := under (shifted (w.g (.inl (.cover .view v i))) (List.replicate 48 0 ++ y)) (List.replicate 48 0 ++ y)) (S := S) hi (es ▸ cn.1) (fun u => (o u).elim)
      (fun l y' v' j P => by
        show B'.pads.lookup _ = _ ↔ ∃ S, s'.formed.lookup _ = _ ∧ s'.held.lookup _ = _ ∧ (_ ∨ s'.Whole _ _ _)
        rw [same.2.2.2, es]; exact pads_kept sl ag hi (.inr (.inr (es ▸ o')))) fun t' x' H' a => ?_⟩
    · exact same.1
    · exact same.2.1
    · exact fun c _ => by rw [← same.2.2.1]
    · rw [sealing_on, s.th, s.task, dp, s.past]; unfold sealingOn
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := shell w.B d l) (K := w.K) h.static.shown ..)).trans ?_)
      rw [ms]
      refine (acts_pos (by exact s.new)).trans ((acts_then _ (acts_get ..)).trans ?_)
      refine (acts_neg (by exact o)).trans ?_
      refine (acts_then _ ((acts_then _ (acts_lift _ (rights_cell ..))).trans (acts_pure ..))).trans ((acts_then _ (acts_modify ..)).trans
        ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_)))
      simp only [lookup_at, Option.getD_some, hd']
      rw [← eb]; subst eB; rfl
    · obtain ⟨rfl, rfl, rfl⟩ := At.same hf.apart at' a
      show _ = under ((s'.held.lookup _).elim _ _) _
      rw [hd', show bytesAt D w.g s'.vault.keys w.S.recs t x _ v = y by rw [ks, ey]]; rfl
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
