import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsKeepingTail
/-! # From values set anew to private cells -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (put_same puts puts_off puts_at fill_all)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type} {d : Picks G} {T : Tab (Joint G)} {T' T₀ T₁ : Tab (Below G)} {O O' : Cell G ⊕ Ora → Prop}
  {l : Label} {v : Dig} {i j : Party G} {s t : Mid G} {w : Pt G → Option Stream} {S : Finset (Party G)} {M n : ℕ}

theorem ok_formedBy {held} (z) (h : Ok t z) : Ok (formedBy t l v S i held) z := by
  rcases z with z | z
  swap; · trivial
  cases z with
  | mark => exact h.imp_left (.imp (fun g => gave_formedBy.2 (.inr g)) fun g => gave_formedBy.2 (.inr g))
  | cover => exact gave_formedBy.2 (.inr h)
  | markHash => exact List.mem_append_right _ h
  | _ => trivial
theorem ok_after {x : Svc G} (z) (h : Ok t z) : Ok (reset s (after x t) t.formed t.fresh t.held) z := by
  rcases z with z | z
  swap; · trivial
  cases z with
  | mark => exact h.imp_right (.imp gone_after gone_after)
  | cover | markHash => exact h
  | _ => trivial
theorem held_none (k : Kept t) (g : ¬ t.Gave l v i) : t.held.lookup (l, v, i) = none :=
  Option.not_isSome_iff_eq_none.1 fun h => g (k.held _ _ _ h)
theorem Wrote.bareBy (r : Wrote t w T') (k : Kept t) (g : ¬ t.Gave l v i) (e : news t l v S i = []) : Wrote (formedBy t l v S i []) w T' := by
  have f : (formedBy t l v S i []).fresh = t.fresh := by simp only [formedBy, e]; rfl
  refine ⟨fun l' v' i' z S' a b => r.cover l' v' i' z S' a ?_, r.bare, fun v' j' i' m => ?_, fun v' j' i' y m => r.stale _ _ _ _ (f ▸ m)⟩
  · rwa [formedBy_lookup, if_neg fun c => by cases c; cases (held_none k g).symm.trans a] at b
  · obtain ⟨l', a, P, g', x⟩ := r.hash v' j' i' (f ▸ m)
    exact ⟨l', a, P, gave_formedBy.2 (.inr g'), x⟩
/-- The cells that may be filled while party i forms its first message on v, before its new tags are drawn. -/
def Early (t : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (z : Cell G ⊕ Ora) : Prop :=
  Ok t z ∨ (∃ j, z = .inl (.mark l i j v)) ∨ ∃ j ∉ news t l v S i, z = .inl (.mark l j i v)
theorem early_ok {held} (z) (h : Early t l v S i z) : Ok (formedBy t l v S i held) z := by
  rcases h with h | ⟨j, rfl⟩ | ⟨j, -, rfl⟩
  exacts [ok_formedBy z h, .inl (.inl (gave_formedBy.2 (.inl rfl))), .inl (.inr (gave_formedBy.2 (.inl rfl)))]
theorem known_map {js : List (Party G)} {f : Party G → Mark} (h : ∀ j ∈ js, Has T' l j i v (f j)) : Known T' l v i js (js.map f) := by
  induction js with
  | nil => exact .nil
  | cons j js ih => exact .cons (h j (.head _)) (ih fun j m => h j (.tail _ m))
theorem of_map {Q : Party G → Mark → Prop} {js : List (Party G)} {f : Party G → Mark} (h : List.Forall₂ Q js (js.map f)) : ∀ j ∈ js, Q j (f j) := by
  induction js with
  | nil => nofun
  | cons j js ih => cases h with | cons q h => exact fun k m => (List.mem_cons.1 m).elim (fun e => e ▸ q) (ih h k)
theorem drawMap {A B : Type} (q : PMF A) (f : A → B) {k : B → High G α} {p : Low G β} {P} (h : Down (.draw q fun a => k (f a)) T p T' P) :
    Down (.draw (q.map f) k) T p T' P := fun W W' x => by
  refine le_of_eq_of_le ?_ (h W W' x)
  refine (lazy_drawn _ (fun b => k b >>= W) T).trans (Eq.trans ?_ (lazy_drawn q (fun a => k (f a) >>= W) T).symm)
  rw [avg_map]; rfl

/-- The first close of a party whose key is not out. -/
theorem setting (k : Kept t) (hi : i ∉ gone t) (ag : t.Agrees l v S) (g : ¬ t.Gave l v i) (r : Wrote t w T')
    (h : Inv (Early t l v S i) d T₀ T T') (o : Party G → Mark) (old : ∀ j ∈ others S i, j ∉ news t l v S i → Has T' l j i v (o j)) (m : Bytes)
    {P : (List Mark × Picks G) × Written G → Tab (Joint G) → Mid G → Tab (Below G) → Prop} (c : ℕ)
    (u : ∀ u d w T' z, let t' := formedBy t l v S i [((l, v, i), z)]
      Inv (Ok t') d T₀ T T' → Wrote t' w T' → Known T' l v i (others S i) u → P ((u, d), c, w) T t' T') :
    let ns := news t l v S i
    Down (.draw ((unif (Party G → Mark)).map fun a => (points l v i (others S i) ns ((others S i).map o) a, a)) fun z =>
      .draw (unif (Fin z.1.length → Stream)) fun y =>
        .ret ((dueOf (others S i) ns ((others S i).map o) z.2, drawnBy d l v i ns z.2), c, Redraw.write w z.1 y)) T
      (formedBy t l v S i <$> ((fun c => [((l, v, i), 0, shifted c m)]) <$> look (.cover l v i))) T' P := by
  intro ns
  have nd : ns.Nodup := (nodup_others S i).filter _
  have ji (j) (mj : j ∈ ns) : j ≠ i := (Finset.mem_erase.1 (mem_others.1 (mem_news.1 mj).1)).1
  have none' (z) (p : ¬ Plain z) (n : ¬ Early t l v S i z) : T' z = none := by_contra fun x => n (h.unread z p x)
  have stale (j) : (v, j, i) ∉ t.fresh := fun f => by
    obtain ⟨l', S', e, -⟩ := k.fresh _ _ _ f
    obtain ⟨rfl, -⟩ := ag _ (lookup_mem e) rfl
    exact g (by unfold Mid.Gave; rw [e]; rfl)
  let e (j : Party G) : Cell G ⊕ Ora := .inl (.mark l j i v)
  have inj : Injective e := fun _ _ x => by cases x; rfl
  have free (j) (mj : j ∈ ns) : T' (e j) = none := none' _ id (by
    rintro (x | ⟨_, x⟩ | ⟨j', n, x⟩)
    · exact x.elim (·.elim (mem_news.1 mj).2.2 g) (·.elim (mem_news.1 mj).2.1 hi)
    · cases x; exact ji _ mj rfl
    · cases x; exact n mj)
  refine drawMap _ _ (Sim.drawL _ (fun a => puts e (fun j a => a j) T' a ns) (fun p => fill_all (Y := Mark) inj (fun j a => a j) (fun j a y => update a j y)
    (fun _ y => y) (fun _ _ => rfl) (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp) (fun _ _ _ _ x => update_of_ne x ..) p nd free) fun a _ => ?_)
  let pts := points l v i (others S i) ns ((others S i).map o) a
  have nd' : (pts.map cellOf).Nodup := by
    simp only [pts, points, List.map_cons, List.map_map]
    refine List.nodup_cons.2 ⟨fun x => ?_, nd.map fun _ _ x => by cases x; rfl⟩
    obtain ⟨_, -, x⟩ := List.mem_map.1 x; cases x
  have cells {z} (x : z ∈ pts.map cellOf) : z = .inl (.cover l v i) ∨ ∃ j ∈ ns, z = .inl (.markHash v j i) := by
    simp only [pts, points, List.map_cons, List.map_map] at x
    exact (List.mem_cons.1 x).imp_right fun x => let ⟨j, mj, x⟩ := List.mem_map.1 x; ⟨j, mj, x.symm⟩
  have empty {z} (x : z ∈ pts.map cellOf) : T' z = none := by
    rcases cells x with rfl | ⟨j, -, rfl⟩
    · exact none' _ id (by rintro (x | ⟨_, ⟨⟩⟩ | ⟨_, -, ⟨⟩⟩); exact g x)
    · exact none' _ id (by rintro (x | ⟨_, ⟨⟩⟩ | ⟨_, -, ⟨⟩⟩); exact stale j x)
  have apart {z} (x : z ∈ pts.map cellOf) : ∀ j ∈ ns, e j ≠ z := by
    rcases cells x with rfl | ⟨j, -, rfl⟩ <;> exact fun _ _ => nofun
  refine Sim.drawL _ (fun y => fills m (puts e (fun j a => a j) T' a ns) pts y) (fun p => fills_law m p pts _ nd' fun x mx =>
    (puts_off (apart (List.mem_map_of_mem mx))).trans (empty (List.mem_map_of_mem mx))) fun y _ => ?_
  obtain ⟨s₁, s₂, s₃⟩ := fills_spec m pts y w (puts e (fun j a => a j) T' a ns) nd'
  generalize fills m (puts e (fun j a => a j) T' a ns) pts y = T₂ at s₁ s₃ ⊢
  generalize Redraw.write w pts y = w₂ at s₂ s₃ ⊢
  have keep (z) (n : z ∉ pts.map cellOf) (n' : ∀ j ∈ ns, e j ≠ z) : T₂ z = T' z := (s₁ z n).trans (puts_off n')
  have off {z} (n : z ≠ .inl (.cover l v i)) (n' : ∀ j ∈ ns, z ≠ .inl (.markHash v j i)) : z ∉ pts.map cellOf := fun x =>
    (cells x).elim n fun ⟨j, mj, x⟩ => n' j mj x
  have drawn (j) (mj : j ∈ ns) : T₂ (e j) = some (a j) := (s₁ (.inl (.mark l j i v)) (off nofun fun _ _ => nofun)).trans (puts_at inj mj)
  have ext : Ext T' T₂ := fun z x hx => by
    by_cases n : z ∈ pts.map cellOf
    · cases (empty n).symm.trans hx
    by_cases n' : ∃ j ∈ ns, e j = z
    · obtain ⟨j, mj, rfl⟩ := n'; cases (free j mj).symm.trans hx
    · exact (keep z n fun j mj x => n' ⟨j, mj, x⟩).trans hx
  obtain ⟨P₀, c₁, c₂⟩ := s₃ _ (.head _)
  refine Sim.knownR (z := Sum.inl (Cell.cover l v i)) c₂ (.pure ?_)
  have due : Known T₂ l v i (others S i) (dueOf (others S i) ns ((others S i).map o) a) := by
    rw [dueOf_map]
    refine known_map fun j mj => ?_
    split_ifs with x
    exacts [drawn j x, (old j mj x).ext ext]
  have pt {x} (mx : x ∈ pts) : x = .cover l (total (dueOf (others S i) ns ((others S i).map o) a)) v i ∨ ∃ j ∈ ns, x = .hash v j i (a j) :=
    (List.mem_cons.1 mx).imp_right fun x => let ⟨j, mj, x⟩ := List.mem_map.1 x; ⟨j, mj, x.symm⟩
  have look' (l' v' i') : List.lookup (l', v', i') ([((l, v, i), ((0 : Mark), shifted (shifted P₀ m) m))] ++ t.held) =
      if (l', v', i') = (l, v, i) then some (0, P₀) else t.held.lookup (l', v', i') := by
    rw [shifted_back, List.singleton_append, List.lookup_cons]; split_ifs with x
    · rw [x, BEq.rfl]
    · rw [beq_false_of_ne x]
  refine u _ _ _ _ _ ⟨fun z p => ?_, fun l' j' i' v' => ?_, fun l' y' v' i' => ?_, fun v' j' i' y' => ?_, fun z p x => ?_, h.ext.trans ext⟩
    ⟨fun l' v' i' z S' x₁ x₂ => ?_, fun l' v' i' y' x => ?_, fun v' j' i' x => ?_, fun v' j' i' y' x => ?_⟩ due
  · rw [keep z (off (by rintro rfl; exact p) (by rintro _ _ rfl; exact p)) (by rintro _ _ rfl; exact p)]; exact h.plain z p
  · unfold drawnBy; split_ifs with x
    · obtain ⟨rfl, mj, x⟩ := x; cases x; exact drawn _ mj
    · rw [keep (.inl (.mark l' j' i' v')) (off nofun fun _ _ => nofun) fun j mj y => x (by cases y; exact ⟨rfl, mj, rfl⟩)]; exact h.marks ..
  · rw [keep (.inl (.base (.cover l' y' v' i'))) (off nofun fun _ _ => nofun) fun _ _ => nofun]; exact h.cover ..
  · rw [keep (.inl (.base (.markHash v' j' i' y'))) (off nofun fun _ _ => nofun) fun _ _ => nofun]; exact h.hash ..
  · by_cases n : z ∈ pts.map cellOf
    · rcases cells n with rfl | ⟨j, mj, rfl⟩
      exacts [gave_formedBy.2 (.inl rfl), List.mem_append_left _ (List.mem_map.2 ⟨j, mj, rfl⟩)]
    by_cases n' : ∃ j ∈ ns, e j = z
    · obtain ⟨j, mj, rfl⟩ := n'; exact .inl (.inr (gave_formedBy.2 (.inl rfl)))
    · rw [keep z n fun j mj x => n' ⟨j, mj, x⟩] at x; exact early_ok z (h.unread z p x)
  · replace x₁ := (look' ..).symm.trans x₁
    rw [formedBy_lookup] at x₂
    split_ifs at x₁ x₂ with x
    · cases x; cases x₁; cases x₂
      refine ⟨_, due, fun y' => ?_⟩
      split_ifs with x
      · rw [x]; exact c₁
      · rw [s₂ _ fun mx => (pt mx).elim (fun y => x (Pt.cover.inj y).2.1) fun ⟨_, _, y⟩ => nomatch y]; exact r.bare _ _ _ _ (held_none k g)
    · obtain ⟨u', q, c'⟩ := r.cover _ _ _ _ _ x₁ x₂
      refine ⟨u', q.ext ext, fun y' => ?_⟩
      rw [s₂ _ fun mx => (pt mx).elim (fun y => x (by cases y; rfl)) fun ⟨_, _, y⟩ => nomatch y]; exact c' y'
  · replace x := (look' ..).symm.trans x
    split_ifs at x with x'
    rw [s₂ _ fun mx => (pt mx).elim (fun y => x' (by cases y; rfl)) fun ⟨_, _, y⟩ => nomatch y]; exact r.bare _ _ _ _ x
  · rcases List.mem_append.1 x with x | x
    · obtain ⟨j, mj, x⟩ := List.mem_map.1 x
      cases x
      obtain ⟨P₁, h₁, h₂⟩ := s₃ (.hash v j' i (a j')) (.tail _ (List.mem_map.2 ⟨j', mj, rfl⟩))
      refine ⟨l, a j', P₁, gave_formedBy.2 (.inl rfl), drawn _ mj, h₂, fun y' => ?_⟩
      split_ifs with x
      · rw [x]; exact h₁
      · rw [s₂ (.hash v j' i y') fun mx => (pt mx).elim nofun fun ⟨_, _, y⟩ => x (by cases y; rfl)]; exact r.stale _ _ _ _ (stale _)
    · obtain ⟨l', a', P', g', e₁, e₂, c'⟩ := r.hash _ _ _ x
      refine ⟨l', a', P', gave_formedBy.2 (.inr g'), ext _ _ e₁, ext _ _ e₂, fun y' => ?_⟩
      rw [s₂ (.hash v' j' i' y') fun mx => (pt mx).elim nofun fun ⟨j, _, y⟩ => stale j (by cases y; exact x)]; exact c' y'
  · rw [s₂ (.hash v' j' i' y') fun mx => (pt mx).elim nofun fun ⟨j, mj, y⟩ => x (by cases y; exact List.mem_append_left _ (List.mem_map.2 ⟨_, mj, rfl⟩))]
    exact r.stale _ _ _ _ fun y => x (List.mem_append_right _ y)

def Rel (M n : ℕ) (a : (Mid G × Picks G) × Written G) (T : Tab (Joint G)) (t : Mid G) (T' : Tab (Below G)) : Prop :=
  a.1.1 = { t with held := [] } ∧ a.2.1 + n ≤ M ∧ Kept t ∧ Inv (Ok t) a.1.2 (fun _ => none) T T' ∧ Wrote t a.2.2 T'
theorem Inv.back (h : Inv O d T₀ T T') : Inv O d (fun _ => none) T T' := h.mono (fun _ x => x) nofun
theorem closing {c : ℕ} (hi : i ∉ gone t) (ag : t.Agrees l v S) (h : Rel M (n + 1) (({ t with held := [] }, d), c, w) T t T') (last : Bool) (m : Bytes) :
    Down (closeUp true M (1 / 2 ^ 384) { t with held := [] } d i l v S last m (c, w)) T (softClose t i l v S last m) T'
      fun r T r' T' => r.1 = r'.1 ∧ Rel M n r.2 T r'.2 T' := by
  obtain ⟨-, le, k, h, r⟩ := h
  dsimp only at le h r
  rw [softClose_eq]; unfold closeUp
  refine Sim.left (loop (fun j T a => Has T l i j v a) (fun _ _ _ _ q e => q.ext e) _ (fun j _ _ _ _ h => h.mark (.inr (.inl ⟨j, rfl⟩))) _ _
    (h.here.mono (O' := Early t l v S i) (fun _ => .inl) (Ext.refl _))) fun give T T₁ ⟨h, q⟩ => known (a := fun _ => i) (b := id) (fun _ => rfl) q ?_
  replace r := r.ext h.ext
  refine Sim.bind (P := fun a T t' T' => a.2.1 + n ≤ M ∧ Kept t' ∧ t'.formed.lookup (l, v, i) = some S ∧ Wrote t' a.2.2 T' ∧
    Known T' l v i (others S i) a.1.1 ∧ Inv (Ok t') a.1.2 T' T T' ∧
    (if t.Gave l v i then { t with held := [] } else formedBy { t with held := [] } l v S i []) = { t' with held := [] }) ?_
    fun a T t' T' ⟨le, k, e, r, q, h, s⟩ => (tail k e r q h give last _ _).mono fun ⟨_, _⟩ T ⟨_, _⟩ T' ⟨e₁, e₂, e₃, h⟩ => ?_
  swap
  · cases e₂; cases e₃; exact ⟨e₁, s, le, k, h.back, r.ext h.ext⟩
  unfold dueUp; dsimp only
  by_cases g : t.Gave l v i
  · obtain ⟨S', e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨-, rfl⟩ := ag _ (lookup_mem e) rfl
    have h' : Inv (Ok t) d T₁ T T₁ := h.here.mono (fun z x => by
      rcases x with x | ⟨j, rfl⟩ | ⟨j, -, rfl⟩
      exacts [x, .inl (.inl g), .inl (.inr g)]) (Ext.refl _)
    rw [if_pos (.inl g), if_pos g]
    exact Sim.left (h'.due _ fun _ _ => .inl (.inr g)) fun u T T' ⟨h, q⟩ => .pure ⟨show c + n ≤ M by omega, k, e, r.ext h.ext, q, h.here, if_pos g⟩
  rw [if_neg g]
  by_cases ne : news t l v S i = []
  · rw [if_pos (.inr ne), if_neg (not_not.2 ne)]
    refine Sim.left (h.here.due _ fun j _ => .inr (.inr ⟨j, by rw [ne]; nofun, rfl⟩)) fun u T T' ⟨h, q⟩ => .pure ⟨show c + n ≤ M by omega, k.formed ag g (by rw [if_pos ne]),
      by rw [formedBy_lookup, if_pos rfl], (r.ext h.ext).bareBy k g ne, q, h.here.mono early_ok (Ext.refl _), if_neg g⟩
  rw [if_neg (by exact not_or.2 ⟨g, ne⟩), if_pos ne]
  refine Sim.left (loop (fun j T a => j ∉ news t l v S i → Has T l j i v a) (fun _ _ _ _ q e x => (q x).ext e) _ (fun j _ _ _ _ h => ?_) _ _ h.here)
    fun olds T T' ⟨h, q⟩ => ?_
  · by_cases x : j ∈ news t l v S i
    · rw [if_pos (by exact x)]; exact .pure ⟨h, fun n => (n x).elim⟩
    · rw [if_neg (by exact x)]; exact (h.mark (.inr (.inr ⟨j, x, rfl⟩))).mono fun _ _ _ _ y => ⟨y.1, fun _ => y.2⟩
  obtain ⟨o, rfl⟩ := listed (nodup_others S i) q.length_eq.symm
  obtain ⟨j₀, m₀⟩ := List.exists_mem_of_ne_nil _ ne
  rw [if_pos ⟨show c < M by omega, mass o (nodup_others S i) m₀ (mem_news.1 m₀).1⟩]
  exact setting k hi ag g (r.ext h.ext) h.here o (of_map q) _ (c + 1) fun u d w T' z h r q =>
    ⟨by dsimp only; omega, k.formed ag g (by rw [if_neg ne]; exact ⟨_, rfl⟩), by rw [formedBy_lookup, if_pos rfl], r, q, h.here, if_neg g⟩
theorem Rel.keep {a : (Mid G × Picks G) × Written G} {T₂ T₂'} (h : Rel M n a T t T') (u : Inv (Ok t) a.1.2 T' T₂ T₂') : Rel M n a T₂ t T₂' :=
  ⟨h.1, h.2.1, h.2.2.1, u.back, h.2.2.2.2.ext u.ext⟩
theorem Inv.plainly {p : Low G α} (u : Only Plain p) : ∀ T T', Inv O d T₀ T T' → Down (lifted p) T p T' fun a T a' T' => a = a' ∧ Inv O d T₀ T T' := by
  induction p with
  | ret a => exact fun T T' h => .pure ⟨rfl, h⟩
  | draw q k ih => exact fun T T' h => .draw q fun b _ => ih b (u b) T T' h
  | ask z k ih =>
    exact fun T T' h => Sim.left (f := fun y => lifted (k y)) (h.read (z := .inl z) (z' := z) (fun y => y) (PMF.map_id _)
      (Option.map_id'.trans (h.plain _ u.1)) (h.putPlain u.1)) fun y T T' x => Sim.knownR x.2 (ih y (u.2 y) T T' x.1)
def closes : Svc G → Bool | .want _ (.close ..) => true | _ => false
theorem step (n : ℕ) (x : Svc G) (a : (Mid G × Picks G) × Written G) (T t T') (h : Rel M (n + (closes x).toNat) a T t T') :
    Down (jointHost true M (1 / 2 ^ 384) x a) T (soft true x t) T' fun r T r' T' => r.1 = r'.1 ∧ Rel M n r.2 T r'.2 T' := by
  obtain ⟨⟨s, d⟩, c, w⟩ := a
  obtain rfl : s = { t with held := [] } := h.1
  have h₀ : Rel M n (({ t with held := [] }, d), c, w) T t T' := ⟨rfl, le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) h.2.1, h.2.2⟩
  obtain ⟨-, le, k, i₀, r⟩ := id h₀
  by_cases f : flat x
  · rw [joint_flat _ f, flat_soft f, show mid true false x { t with held := [] } = _ from flat_eq f true false true true t t.formed t.fresh [],
      lifted, Hop.via_map, Functor.map_map]
    have e := flat_eq f true true true true t t.formed t.fresh t.held
    refine (congrArg (fun p => Down _ T p T' _) (show mid true true x t = _ from e)).mpr
      (Sim.map ((Inv.plainly (flat_only f true true t) T T' i₀.here).mono ?_))
    · rintro y T₂ _ T₂' ⟨rfl, u⟩
      exact ⟨rfl, rfl, le, k.after .., u.back.mono ok_after (Ext.refl _), let r := r.ext u.ext; ⟨r.cover, r.bare, r.hash, r.stale⟩⟩
  have pt (x : Point G) : Down ((·, (({ t with held := [] } : Mid G), d), c, w) <$> askUp { t with held := [] } d w x) T
      ((·, t) <$> t.vault.ask look (glance true t) x) T' fun r T r' T' => r.1 = r'.1 ∧ Rel M n r.2 T r'.2 T' :=
    Sim.map ((peek_point k i₀.here r x).mono fun _ _ _ _ u => ⟨u.1, h₀.keep u.2⟩)
  rcases x with z | x | z | j | ⟨i, x⟩
  · exact (f rfl).elim
  · rw [joint_ask]; exact pt x
  · exact (f rfl).elim
  · exact (f rfl).elim
  by_cases hi : i ∈ gone t
  · cases x with
    | pub x => rw [joint_pub, if_pos (by exact hi)]; simp only [soft, peek, if_pos hi]; exact .pure ⟨rfl, h₀⟩
    | close => rw [joint_close, if_pos (.inl (by exact hi))]; simp only [soft, hi, true_or, if_true]; exact .pure ⟨rfl, h₀⟩
    | due => rw [joint_due, if_pos (.inl (by exact hi))]; simp only [soft, peek, hi, true_or, if_true]; exact .pure ⟨rfl, h₀⟩
    | expects => rw [joint_expects, if_pos (.inl (by exact hi))]; simp only [soft, peek, hi, true_or, if_true]; exact .pure ⟨rfl, h₀⟩
    | _ => exact (f rfl).elim
  cases x with
  | pub x => rw [joint_pub, if_neg (by exact hi)]; simp only [soft, peek, if_neg hi]; exact pt x
  | close l v S last m =>
    rw [joint_close]; simp only [soft, hi, false_or]
    by_cases ag : t.Agrees l v S
    · rw [if_neg (by exact not_not.2 ag), if_neg (not_not.2 ag)]; exact closing hi ag h last m
    · rw [if_pos (by exact ag), if_pos ag]; exact .pure ⟨rfl, h₀⟩
  | due v S y =>
    rw [joint_due]; simp only [soft, peek, not_true, false_and, or_false, hi, false_or]
    split_ifs with e
    · exact .pure ⟨rfl, h₀⟩
    have g : t.Gave .view v i := by unfold Mid.Gave; rw [not_not.1 e]; rfl
    rw [Functor.map_map]
    exact Sim.left (i₀.here.due _ fun _ _ => .inl (.inr g)) fun u T₂ T₂' ⟨x, q⟩ => Known.sum q (.pure ⟨rfl, h₀.keep x⟩)
  | expects v j y =>
    rw [joint_expects]; simp only [soft, peek, not_true, false_and, or_false, hi, false_or]
    split_ifs with e
    swap; · exact .pure ⟨rfl, h₀⟩
    have g : t.Gave .view v i := by obtain ⟨S, e, -⟩ := e; unfold Mid.Gave; rw [Option.mem_def.1 e]; rfl
    rw [Functor.map_map]
    exact Sim.left (i₀.here.mark (.inl (.inr g))) fun u T₂ T₂' ⟨x, q⟩ => Has.known q (.pure ⟨rfl, h₀.keep x⟩)
  | _ => exact (f rfl).elim
theorem keeping : Keeping := fun G B M h => by
  have c : Law.Calls closes (B ()) M := by
    convert h using 2; rename_i x
    rcases x with _ | _ | _ | _ | ⟨_, x⟩
    iterate 4 rfl
    cases x <;> rfl
  rw [redraw_eq, softened, on_eq]
  refine lazy_of_sim _ fun K => (Sim.serve (fun _ => false) closes (Rel M) (fun n x a T t T' _ => step n x a T t T') (B ()) M _ _ _ _ (calls_none _) c
    ⟨rfl, (Nat.zero_add _).le, kept_init K, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ n => (n rfl).elim, Ext.refl _⟩,
      ⟨nofun, fun _ _ _ _ _ => rfl, nofun, fun _ _ _ _ _ => rfl⟩⟩).mono fun r _ r' _ ⟨e, _, u, _⟩ => ?_
  rw [e, u]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
