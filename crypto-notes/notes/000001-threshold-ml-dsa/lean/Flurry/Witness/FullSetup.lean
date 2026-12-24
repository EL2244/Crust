import Flurry.Witness.FullKey
/-! # The list, the joins, the vouches and the certificate along the path -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey}

/-- The lasting keys of the path, with each party's signature on each string. -/
structure Lasting (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (H : Bytes → Out)
    extends Keys G I K where
  (sig : Party G → Bytes → I.Sig) (idGen : ∀ i, May H I.keygen (id i)) (kemGen : ∀ i, May H K.keygen (kem i))
  (sign : ∀ i m, May H (I.sign (id i).2 m) (some (sig i m))) (verify : ∀ i m, May H (I.verify (id i).1 m (sig i m)) True)
  (apart : ∀ j, Injective fun i => (link i j).1) (enc : ∀ i j, May H (K.encaps (kem j).1) (link i j))
  (dec : ∀ i j, May H (K.decaps (kem j).2 (link i j).1) (link i j).2)
theorem Keys.Work.lasting {H} {Λ : Keys G I K} (h : Λ.Work H) : ∃ Λ' : Lasting G I K H, Λ'.toKeys = Λ := by
  choose s h1 h2 using fun i => (h.1 i).2
  exact ⟨⟨Λ, s, fun i => (h.1 i).1, fun j => (h.2 j).1, h1, h2, fun j => (h.2 j).2.1, fun i j => ((h.2 j).2.2 i).1,
    fun i j => ((h.2 j).2.2 i).2⟩, rfl⟩
variable {g : (z : Bytes ⊕ GIn G) → Low G z} (Λ : Lasting G I K (fv g)) (a : Rho × Mat) (S : Strings G K) (own : Party G → PairKey)
abbrev Lasting.under := Full.under g (fun i => (Λ.id i).2) (fun i => (Λ.kem i).2) a
abbrev Lasting.top := Full.top g (fun i => (Λ.id i).2) (fun i => (Λ.kem i).2) a S (fun i => (Λ.kem i).1) own
abbrev Lasting.text (i j : Party G) : Bytes := S.pair [] (i, j, (Λ.link i j).1)
/-- The pair key of the link from i to j. -/
def Lasting.key (i j : Party G) : PairKey := g (.inr (keyAt (Λ.link i j).2 [] i j))
/-- The desk once the list is fixed and the parties of E have joined. -/
def Desked (E : Finset (Party G)) (d : Desk G I K) : Prop := d.h = some [] ∧ (d.vk = fun i => (Λ.id i).1) ∧
  (∀ i j, i ∉ G.C → i < j → d.sent i j = some ((Λ.link i j).1, Λ.key i j) ∧ (i, Λ.text S i j) ∈ d.signed) ∧ d.joined = E ∧
  ∀ x ∈ d.passed, (x.1, x.2.1) ∈ d.signed
/-- The row of keys of party j. -/
def Lasting.row (j i : Party G) : PairKey := if i = j then own j else if j < i then Λ.key j i else Λ.key i j
theorem Lasting.row_comm (i j : Party G) : Λ.row own i j = Λ.row own j i := by
  rcases lt_trichotomy i j with l | rfl | l
  · simp [row, l, l.ne, l.ne', l.not_gt]
  · rfl
  · simp [row, l, l.ne, l.ne', l.not_gt]
variable {Λ a S own}
theorem Desked.sign {E d} (h : Desked Λ S E d) (x) : Desked Λ S E { d with signed := x :: d.signed } :=
  ⟨h.1, h.2.1, fun i j a b => ⟨(h.2.2.1 i j a b).1, .tail _ (h.2.2.1 i j a b).2⟩, h.2.2.2.1, fun y hy => .tail _ (h.2.2.2.2 y hy)⟩
theorem Desked.pass {E d} (h : Desked Λ S E d) {i m} (hm : (i, m) ∈ d.signed) (u) :
    Desked Λ S E { d with passed := (i, m, u) :: d.passed } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy => by rcases hy with _ | ⟨_, hy⟩; exacts [hm, h.2.2.2.2 y hy]⟩

theorem list_run {s : St G} {P} (hp : ∀ out d, (∀ i j, i ∉ G.C → i < j → out i j = some ((Λ.link i j).1, some (Λ.sig i (Λ.text S i j)))) →
      Desked Λ S ∅ d → P out (d, s)) :
    (Λ.top a S own).W (move (.list [] (fun i => (Λ.id i).1) fun i => (Λ.kem i).1)) (⟨none, fun i => (Λ.id i).1, fun _ _ => none, ∅, [], []⟩, s) P := by
  let J := Λ.under a
  let w (i j : Party G) := if i ∉ G.C ∧ i < j then some (((Λ.link i j).1, Λ.key i j), some (Λ.sig i (Λ.text S i j))) else none
  let Inv (n : ℕ) (t : Desk G I K × St G) : Prop := t.2 = s ∧ (t.1.vk = fun i => (Λ.id i).1) ∧ t.1.joined = ∅ ∧ t.1.passed = [] ∧
    ∀ i j : Party G, i.val < n → i ∉ G.C → i < j → (i, Λ.text S i j) ∈ t.1.signed
  refine top_move (J.bind (under_get (J.bind (under_test ⟨rfl, nofun⟩ (J.bind (J.loop w Inv (fun i t ht => ?_)
    ⟨rfl, rfl, rfl, rfl, nofun⟩ ?_))))))
  · refine J.loop (w i) (fun n t => Inv i t ∧ ∀ j : Party G, j.val < n → i ∉ G.C → i < j → (i, Λ.text S i j) ∈ t.1.signed) ?_
      ⟨ht, nofun⟩ fun t ⟨⟨a, b, c, d, f⟩, l⟩ => ⟨rfl, a, b, c, d, fun x j hx hc hl => ?_⟩
    · rintro j ⟨d, t⟩ ⟨⟨h1, h2, h3, h4, h5⟩, l⟩
      by_cases c : i ∉ G.C ∧ i < j
      · rw [if_pos c, ite_self]
        refine J.bind (under_encaps (Λ.enc i j) (J.bind (under_signs (Λ.sign _ _) (J.pure ⟨(if_pos c).symm,
          ⟨h1, h2, h3, h4, fun x y a b c => .tail _ (h5 x y a b c)⟩, fun x hx hc hl => ?_⟩))))
        by_cases e : x = j
        · subst e; exact .head _
        · exact .tail _ (l x (by have := Fin.val_ne_of_ne e; omega) hc hl)
      · rw [if_neg c]
        refine J.pure ⟨(if_neg c).symm, ⟨h1, h2, h3, h4, h5⟩, fun x hx hc hl => l x ?_ hc hl⟩
        have : x ≠ j := fun e => c ⟨hc, e ▸ hl⟩
        have := Fin.val_ne_of_ne this; omega
    · by_cases e : x = i
      · subst e; exact l j j.2 hc hl
      · exact f x j (by have := Fin.val_ne_of_ne e; omega) hc hl
  rintro ⟨d, _⟩ ⟨rfl, h2, h3, h4, h5⟩
  refine J.bind (under_modify (J.pure (hp _ _ (fun i j hc hl => ?_) ⟨rfl, ?_, fun i j hc hl => ⟨?_, h5 i j i.2 hc hl⟩, h3, ?_⟩)))
  · simp only [w, if_pos (And.intro hc hl)]; rfl
  · funext i; dsimp only at h2 ⊢; rw [h2, ite_self]
  · simp only [w, if_pos (And.intro hc hl)]; rfl
  · dsimp only at h4 ⊢; rw [h4]; nofun
theorem join_run {E d m s j c P} (hd : Desked Λ S E d) (hj : j ∉ E) (honest : ∀ i ≤ j, i ∉ G.C)
    (hc : ∀ i < j, c i = ((Λ.link i j).1, Λ.sig i (Λ.text S i j)))
    (hp : ∀ d, Desked Λ S (insert j E) d → P () (d, { m with named := update m.named j (Λ.row own j) }, s)) :
    (Λ.top a S own).W (move (.join j c)) (d, m, s) P := by
  let J := Λ.under a
  refine top_move (J.bind (under_get (J.bind (under_need hd.1 (J.bind (under_test ⟨honest j le_rfl, hd.2.2.2.1 ▸ hj, ?_⟩
    (J.bind (J.loop (fun _ => ()) (fun _ t => t.2 = (m, s) ∧ Desked Λ S E t.1) ?_ ⟨rfl, hd⟩ ?_))))))))
  · intro x hx y hy e
    dsimp only at e; rw [hc x hx, hc y hy] at e
    exact Λ.apart j e
  · rintro i ⟨d, _⟩ ⟨rfl, h⟩
    by_cases l : i < j
    · rw [if_pos l, hc i l]
      exact under_passes (by rw [h.2.1]; exact Λ.verify _ _) ⟨rfl, rfl, h.pass (h.2.2.1 i j (honest i l.le) l).2 _⟩
    · rw [if_neg l]; exact J.pure ⟨rfl, rfl, h⟩
  rintro ⟨d', _⟩ ⟨rfl, h⟩
  refine J.bind (under_test nofun (J.bind (J.loop (Λ.row own j) (fun _ t => t = (d', m, s)) ?_ rfl ?_)))
  · rintro i _ rfl
    rw [Lasting.row]
    by_cases e : i = j
    · rw [if_pos e, if_pos e]; exact J.pure ⟨rfl, rfl⟩
    rw [if_neg e, if_neg e]
    by_cases l : j < i
    · rw [if_pos l, if_pos l, (hd.2.2.1 j i (honest j le_rfl) l).1]; exact J.pure ⟨rfl, rfl⟩
    rw [if_neg l, if_neg l, if_neg (by simp), hc i (lt_of_le_of_ne (not_lt.1 l) e)]
    exact under_decaps (Λ.dec i j) ⟨rfl, rfl⟩
  rintro _ rfl
  exact J.bind (under_below ⟨_, rfl, under_modify (hp _ ⟨h.1, h.2.1, h.2.2.1, congrArg (insert j) h.2.2.2.1, h.2.2.2.2⟩)⟩)
theorem vouch_run {E d m s κ} {c : Key G} {pk v P} (hd : Desked Λ S E d) (hk : m.keys κ = some c) (he : c.done = some (pk, v))
    (ok : c.made ∧ c.checked) (hp : P (some (Λ.sig c.i (S.vouch [] (c.vouch pk))))
      ({ d with signed := (c.i, S.vouch [] (c.vouch pk)) :: d.signed }, m.afterVouch c pk, s)) :
    (Λ.top a S own).W (move (.vouch κ)) (d, m, s) P :=
  let J := Λ.under a
  top_move (J.bind (under_get (J.bind (under_need hd.1 (J.bind (under_below (gets (do_vouch hk he ok (J.bind (under_below
    (gets (do_peek (J.bind (under_need rfl (under_signs (Λ.sign _ _) hp)))))))))))))))
theorem certified_run {E d s} {o : Output G I 1} {P} (hd : Desked Λ S E d) (ok : o.V ⊆ o.f.r.D ∧ G.T ≤ #o.V)
    (hv : ∀ j ∈ o.V, o.vouches j = Λ.sig j (S.vouch [] o.f.r) ∧ (j, S.vouch [] o.f.r) ∈ d.signed)
    (hp : ∀ d, Desked Λ S E d → P () (d, s)) : (Λ.under a).W (certified S o) (d, s) P := by
  let J := Λ.under a
  refine J.bind (under_get (J.bind (under_need hd.1 (J.bind (under_test ok (J.bind (J.loop (fun _ => ())
    (fun _ t => t.2 = s ∧ t.1.signed = d.signed ∧ Desked Λ S E t.1) ?_ ⟨rfl, rfl, hd⟩ ?_)))))))
  · rintro j ⟨d', _⟩ ⟨rfl, e, h⟩
    by_cases l : j ∈ o.V
    · rw [if_pos l, (hv j l).1]
      exact under_passes (by rw [h.2.1]; exact Λ.verify _ _) ⟨rfl, rfl, e, h.pass (e ▸ (hv j l).2) _⟩
    · rw [if_neg l]; exact J.pure ⟨rfl, rfl, e, h⟩
  · rintro ⟨d', _⟩ ⟨rfl, -, h⟩; exact J.pure (hp _ h)
end Flurry.Wit.Full
