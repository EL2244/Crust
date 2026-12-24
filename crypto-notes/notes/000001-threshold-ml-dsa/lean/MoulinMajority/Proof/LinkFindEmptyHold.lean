import MoulinMajority.Proof.CallWalkShow
import MoulinMajority.Proof.LinkFindEmptyBind
import MoulinMajority.Proof.LinkMachHit
import MoulinMajority.Proof.LinkPureAll
import MoulinMajority.Proof.PostPut
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Finding MoulinMajority.ByteBlame.Road.Cells
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {N : ℕ} {z z' : St G} {l : Link G} {t : Task G} {h : RoundLog G} {i j : Party G} {s : HiddenStore G}

theorem pick_spec' {A : Type} [Inhabited A] {p : A → Prop} (h : ∃ x, p x) : p (pick p) := by rw [pick, dif_pos h]; exact h.choose_spec
theorem of_long {x : Bytes} (h : x.length = 64) : ∃ d : Dig, x = List.ofFn d := ⟨fun n => x.getD n 0, List.ext_getElem (by rw [h, List.length_ofFn]) fun i a _ => by
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ a]⟩
theorem integer_lt : ∀ l : Bytes, integer l < 256 ^ l.length
  | [] => Nat.one_pos
  | x :: l => by have := integer_lt l; have := x.2; show x.val + 256 * integer l < 256 ^ (l.length + 1); rw [pow_succ]; omega
theorem chain_base {w : Wires G} {σ t p nb rid y past} (c : Chain g w σ t p nb rid y 1 0 0 past) : Chain g w σ t p nb rid rid 0 0 0 [] := by
  have go {t y n tr st past} (c : Chain g w σ t p nb rid y n tr st past) (u : n ≤ 1) : Chain g w σ t p nb rid rid 0 0 0 [] := by
    induction c with
    | base a b r => exact .base a b r
    | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (by omega)
    | @wave t _ _ _ _ _ _ _ p => have := Pure.passAt_pos (t := t); omega
    | pass => omega
  exact go c le_rfl
theorem first_made (ok : k.Ok) (hz : Good k g z) {f} (m : f ∈ z.2.2.firsts) : Made k z.1 (view z.2) (stat f.2.2) ∧
    ∃ nb, Chain g z.1 (view z.2) f.2.2.task f.2.2.parts nb f.2.2.sid f.2.2.sid 0 0 0 [] := by
  obtain ⟨-, -, ⟨r, -, u⟩, -⟩ := hz.1.1.firsts.1 f m
  obtain ⟨nb, y, c⟩ := u.chain
  exact ⟨(hz.1.1.made _ u.origin).1, nb, chain_base c⟩
theorem same_task (ok : k.Ok) (hz : Good k g z) {f f'} (m : f ∈ z.2.2.firsts) (m' : f' ∈ z.2.2.firsts) (e : f'.2.2.sid = f.2.2.sid) :
    f'.2.2.task = f.2.2.task ∧ f'.2.2.party ∈ (f.2.2.task.parties ∪ f.2.2.task.receivers) \ G.corrupt := by
  obtain ⟨a, nb, c⟩ := first_made ok hz m; obtain ⟨a', nb', c'⟩ := first_made ok hz m'
  have := (Keep.chainInj G k g _ _ ok hz.1.1 hz.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => by omega) (fun _ => by omega) (e ▸ c') c).1
  exact ⟨this, this ▸ a'.seat⟩
theorem number_eq (ok : G.Ok) (b : Batch t) (hi : i ∈ t.parties ∪ t.receivers) (hj : j ∈ t.parties ∪ t.receivers) (e : le 2 (t.number i) = le 2 (t.number j)) : i = j := by
  have lt (a : Party G) : t.number a < 256 ^ 2 := by have := (ok.1 a).2; unfold Task.number; split_ifs <;> omega
  exact Pure.number_inj ok b.1 hi hj (Byte.le_inj (lt i) (lt j) e)
def Src (s : HiddenStore G) (x : Dig) : Dig ⊕ ℕ → Prop | .inl y => y = x ∧ List.ofFn x ∉ s.disclosed.map (·.2) | .inr c => (c, List.ofFn x) ∈ s.disclosed
theorem Src.inj (cl : Clean s) {x x' e} (a : Src s x e) (b : Src s x' e) : x = x' := by
  cases e
  exacts [a.1.symm.trans b.1, List.ofFn_injective (((cl.shown _ a).2 _ b).1 rfl)]
theorem src_of (hz : Good k g z) (td : Tied z.2) (few : (sh z.2).names.length ≤ N) (x : Dig) : ∃ e, Finding.Low N e ∧ Src (sh z.2) x e := by
  by_cases c : List.ofFn x ∈ (sh z.2).disclosed.map (·.2)
  · obtain ⟨p, m, q⟩ := List.mem_map.1 c
    exact ⟨.inr p.1, by rintro _ ⟨⟩; exact (td.src.2.1 _ (td.src.1 p m)).trans_le few, show (_, _) ∈ _ from q ▸ m⟩
  · exact ⟨.inl x, nofun, rfl, c⟩
theorem Src.seen (cl : Clean s) {x e w y} (a : Src s x e) (n : label w ≠ label "audit")
    (free : ∀ c, ∀ p ∈ s.fixed, p.1 ≠ (2, c, label w, encode y)) : Road.seen g s w (List.ofFn x :: y) = cellAt g e w y := by
  rcases seen_cases (g := g) x y cl n with ⟨u, v⟩ | ⟨c, u, v⟩ <;> cases e
  · rw [v, a.1]
  · exact (u (List.mem_map.2 ⟨_, a, rfl⟩)).elim
  · exact (a.2 (List.mem_map.2 ⟨_, u, rfl⟩)).elim
  · rw [v, own_plain (free c), show c = _ from ((cl.shown _ u).2 _ a).2 rfl]; rfl
variable (ok : k.Ok) (hz : Good k g z) (td : Tied z.2) (few : (sh z.2).names.length ≤ N) (apart : ¬ Collided g N z.2.2.firsts) (b : Batch l.task)
  {I : SessionId G} (first : l.sid.length = 64 ∧ ∃ f ∈ z.2.2.firsts, f.2.1 = I ∧ f.2.2.task = l.task ∧ f.2.2.sid = l.sid)
include ok hz td few apart b first
theorem corrupt_dith (hi : i ∈ l.task.parties ∩ G.corrupt) (nonce : I.2.1 i = some (.inr (integer (nonceAt h i))) ∧ (nonceAt h i).length = 64)
    (nu : l.ditherSalt.length = 64) {c} (hc : c < 64) {x : Bytes} (len : x.length = 64) {H}
    (hd : (seen g (sh z.2) "seed" (x :: seedAt l h i c)).read 0 192 = H) :
    dithAt g (sh z.2) l i (x, c) = ditherOf l.task.roundingRow (nth fun j : Fin 8 => cellAt g (pick fun e => Finding.Low N e ∧
      (cellAt g e "seed" (seedAt l h i c)).read 0 192 = H) "dither" [l.sid, l.ditherSalt, le 2 (l.task.number i), le 2 c, le 2 j]) := by
  obtain ⟨x, rfl⟩ := of_long len
  obtain ⟨e, lo, sr⟩ := src_of hz td few x
  obtain ⟨r64, f, mf, f1, f2, f3⟩ := first
  obtain ⟨ho, hc'⟩ := mem_inter.1 hi
  rw [sr.seen hz.2.2 (by decide) fun _ => bound_free hz.2.2 (by simp)] at hd
  obtain ⟨p1, p2⟩ := pick_spec' (p := fun e => Finding.Low N e ∧ (cellAt g e "seed" (seedAt l h i c)).read 0 192 = H) ⟨e, lo, hd⟩
  have ee : pick (fun e => Finding.Low N e ∧ (cellAt g e "seed" (seedAt l h i c)).read 0 192 = H) = e := by_contra fun ne =>
    apart ⟨f, mf, f2 ▸ b, i, f2 ▸ ho, ("seed", seedAt l h i c), .inl ⟨_, c, f1 ▸ nonce.1, hc, by
      rw [f2, show le 64 (integer (nonceAt h i)) = nonceAt h i from integer_inj (by rw [Byte.le_length, nonce.2]) (by
        rw [Byte.integer_le, Nat.mod_eq_of_lt (nonce.2 ▸ integer_lt _)])]; rfl⟩, _, e, ne, p1, lo, p2.trans hd.symm⟩
  rw [ee, dithAt, if_neg fun q => by rw [q] at nu; cases nu]
  refine congrArg (fun v => ditherOf l.task.roundingRow (nth v)) (funext fun j => sr.seen hz.2.2 (by decide) fun c' p mp q => ?_)
  obtain ⟨y, my, c₁, j₁, u⟩ := td.dith p mp (by rw [q])
  obtain ⟨f', mf', g1, g2, g3⟩ := td.known hz.1.1.calm.2.1 y my
  rw [q] at u
  have := Pure.enc_inj (l := [l.sid, l.ditherSalt, le 2 (l.task.number i), le 2 c, le 2 j]) (l' := y.2.dither c₁ ++ [le 2 j₁]) (fun p m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> first | exact Pure.small_of r64 | exact Pure.small_of nu | exact Pure.small_of (Byte.le_length ..))
    (.inr (by simp)) u
  simp only [Link.dither, List.cons_append, List.nil_append, List.cons.injEq] at this
  obtain ⟨t1, t2⟩ := same_task ok hz mf mf' (g3.trans (this.1.symm.trans f3.symm))
  rw [← g2, ← g1, t1, f2] at this; rw [f2] at t2
  exact (mem_sdiff.1 t2).2 (number_eq ok.1 b (mem_union_left _ ho) (mem_sdiff.1 t2).1 this.2.2.1 ▸ hc')
omit few apart td in
theorem never_briefed (hi : i ∈ l.task.parties ∩ G.corrupt) (hj : j ∈ l.task.parties ∩ G.corrupt) : ∀ y ∈ z.2.2.firsts, ∀ j', encode (Finding.keyAt l i j) ≠ encode (Finding.keyAt y.2.2 y.2.2.party j') := by
  intro y my j' u
  obtain ⟨r64, f, mf, -, f2, f3⟩ := first
  have := Pure.enc_inj (fun p m => by
    rcases List.mem_cons.1 m with rfl | m
    exacts [Pure.small_of r64, by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Pure.small_of (Byte.le_length ..)])
    (.inr (by simp only [Finding.keyAt, Link.ends]; split_ifs <;> simp)) u
  obtain ⟨e1, e2⟩ := List.cons.inj this
  obtain ⟨t1, t2⟩ := same_task ok hz mf my (e1.symm.trans f3.symm)
  rw [f2] at t1 t2
  have m : le 2 (l.task.number y.2.2.party) ∈ ({ l with party := i }.ends j).map (le 2 ∘ l.task.number) := by
    rw [e2, t1]; refine List.mem_map.2 ⟨_, ?_, rfl⟩; simp only [Link.ends]; split_ifs <;> simp
  obtain ⟨a, ma, q⟩ := List.mem_map.1 m
  have : a = i ∨ a = j := by simp only [Link.ends] at ma; split_ifs at ma <;> simp at ma <;> tauto
  have c : a ∈ l.task.parties ∩ G.corrupt := by rcases this with rfl | rfl; exacts [hi, hj]
  exact (mem_sdiff.1 t2).2 (number_eq ok.1 b (mem_union_left _ (mem_inter.1 c).1) (mem_sdiff.1 t2).1 q ▸ (mem_inter.1 c).2)
theorem corrupt_key (F : Facts) (hz' : Good k g z') (td' : Tied z'.2) (few' : (sh z'.2).names.length ≤ N) (gr : Grown g z z') (on : On z.2 z'.2)
    (hi : i ∈ l.task.parties ∩ G.corrupt) (hj : j ∈ l.task.parties ∩ G.corrupt) (pt : j ∈ l.task.partners i) {x : Bytes} (len : x.length = 64)
    (hd : (seen g (sh z'.2) "key" (x :: Finding.keyAt l i j)).read 0 192 = keyHash' l h i j)
    (ng : ¬ Guessed' g N z.2.2.firsts ((sh z.2).disclosed.map (·.1)) l h) (a a' : Party G) :
    Finding.arcAt (seen g (sh z.2)) l (List.ofFn (pick fun x : Dig => (seen g (sh z.2) "key" (List.ofFn x :: Finding.keyAt l i j)).read 0 192 =
      keyHash' l h i j)) a a' = Road.arcAt g (sh z'.2) l x a a' := by
  obtain ⟨x, rfl⟩ := of_long len
  have st : List.ofFn x ∈ (sh z.2).disclosed.map (·.2) ∨ List.ofFn x ∉ (sh z'.2).disclosed.map (·.2) := by
    by_contra q; rw [not_or, not_not] at q
    obtain ⟨e, lo, sr⟩ := src_of hz' td' few' x
    rcases e with e | c; · exact sr.2 q.2
    refine ng ⟨b, i, hi, j, pt, (mem_inter.1 hj).2, c, lo c rfl, fun m => ?_, never_briefed ok hz b first hi hj,
      by rwa [sr.seen hz'.2.2 (by decide) fun _ => bound_free hz'.2.2 (by simp)] at hd⟩
    obtain ⟨p, mp, e⟩ := List.mem_map.1 m
    exact q.1 (List.mem_map.2 ⟨p, mp, ((hz'.2.2.shown _ (on.shown.subset mp)).2 _ sr).1 e⟩)
  have stay {w} (y) (n) := seen_stay (w := w) F hz.2.2 hz'.2.2 td.src gr.later x y n st
  rw [stay _ (by decide)] at hd
  have pk := pick_spec' (p := fun x : Dig => (seen g (sh z.2) "key" (List.ofFn x :: Finding.keyAt l i j)).read 0 192 = keyHash' l h i j) ⟨x, hd⟩
  generalize pick (A := Dig) _ = x₀ at pk ⊢
  obtain ⟨e, lo, sr⟩ := src_of hz td few x; obtain ⟨e₀, lo₀, sr₀⟩ := src_of hz td few x₀
  obtain ⟨-, f, mf, -, f2, f3⟩ := first
  rw [sr.seen hz.2.2 (by decide) fun _ => bound_free hz.2.2 (by simp)] at hd
  rw [sr₀.seen hz.2.2 (by decide) fun _ => bound_free hz.2.2 (by simp)] at pk
  obtain rfl : e₀ = e := by_contra fun ne => apart ⟨f, mf, f2 ▸ b, i, f2 ▸ (mem_inter.1 hi).1, ("key", Finding.keyAt l i j),
    .inr ⟨j, f2 ▸ (mem_inter.1 hj).1, by simp only [Finding.keyAt, Link.ends, f2, f3]⟩, _, e, ne, lo₀, lo, pk.trans hd.symm⟩
  obtain rfl := sr₀.inj hz.2.2 sr
  funext u n
  have one (q : Bool) : oneAt g (sh z'.2) l (List.ofFn x₀) a a' u q = (l.streamId a a' u q).input.elim 0 fun y => seen g (sh z.2) y.1 (List.ofFn x₀ :: y.2) := by
    unfold oneAt; rcases e : (l.streamId a a' u q).input with _ | y
    exacts [rfl, stay _ (Road.spot_label e).2]
  simp only [Finding.arcAt, Road.arcAt, one]
end MoulinMajority.ByteBlame.Road.Empty
