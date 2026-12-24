import Block.Active.Proof.Apart.Hosts
/-! # Tests, replies and messages, with cuts and without -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open Suite (lookup)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {K : After F α} {g : Handle G × In G → Γ.Tag × Dealt}
  {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {i j : Party G} {d : Digest G}

abbrev keyFor (n : Name G) (i j : Party G) : Handle G := (keyOf n i j, min i j, max i j)
theorem keyFor_comm (n : Name G) (i j : Party G) : keyFor n j i = keyFor n i j := by rw [keyFor, keyOf_comm, min_comm, max_comm]
theorem nameOf_between (i j : Party G) (d : Digest G) : nameOf (between i j d) = nameOf d := by
  unfold between; split_ifs
  · simp only [nameOf, List.getLast?_map]; cases d.2.getLast? <;> rfl
  · exact nameOf_near d
theorem handle_tag (e x) : handle (tagIn e i j d x) = keyFor (nameOf d) i j := by rw [← nameOf_between i j d]; rfl
/-- Party `i` is cut from the honest party `j` in the session `n`. -/
def Cuts (T : Sides G) (n : Name G) (i j : Party G) : Prop := j ∉ G.C ∧ T.cut i (keyFor n i j)
theorem off_tag {e x} : Off T i j (tagIn e i j d x) ↔ Cuts T (nameOf d) i j := by rw [Off, handle_tag]; rfl
theorem off_test {e x} : Off T i j (tagIn e j i d x) ↔ Cuts T (nameOf d) i j := by rw [Off, handle_tag, keyFor_comm]; rfl
theorem off_back {n} : Off T i j (.inr (n, j, i)) ↔ Cuts T n i j := by rw [Cuts, ← keyFor_comm]; rfl
theorem Grow.cuts {T' : Sides G} (q : Grow T T') {n} : Cuts T' n i j ↔ Cuts T n i j := by rw [Cuts, q.1]; rfl
theorem senders_sub (e : Echo) (t : Task G) : e.senders t ⊆ t.old ∪ t.new := by cases e <;> simp [Echo.senders]
variable (g k i d) in
def Fit (e : Echo) (x : Party G → List ℕ) (tags : Party G → Γ.Tag) : Prop :=
  ∀ j ∈ (e.senders d.1).erase i, (val g k i j (tagIn e j i d (x j))).1 = tags j
theorem testedR (e x tags) : (tested i e d x tags).serve (codeR ρ s K g) (b, k) = pure (Fit g k i d e x tags, b, k) := by
  rw [tested, serve_map, listR (f := fun j => prim (.test e j i d (x j) (tags j))) _ fun j _ => testR e d (x j) (tags j)]
  exact congrArg (fun p => (pure (p, b, k) : Prog K.Z K.V _)) (by simp only [Fit, List.forall_mem_map, mem_sort])
theorem testedL (e x tags) : ∃ T', (tested i e d x tags).serve (codeL ρ s K g) (b, k, T, U) =
    pure ((∀ j ∈ (e.senders d.1).erase i, ¬ Cuts T (nameOf d) i j) ∧ Fit g k i d e x tags, b, k, T', U) ∧ Grow T T' ∧
    ∀ j ∈ (e.senders d.1).erase i, j ∉ G.C → T'.read i (keyFor (nameOf d) i j) := by
  obtain ⟨T', h, q, p⟩ := listL (host := codeL ρ s K g) (b, k, ·, U) (f := fun j => prim (.test e j i d (x j) (tags j)))
    (v := fun j => ¬ Cuts T (nameOf d) i j ∧ (val g k i j (tagIn e j i d (x j))).1 = tags j)
    (P := fun j T => j ∉ G.C → T.read i (keyFor (nameOf d) i j)) (fun _ _ _ p q c => q.2.2 _ _ (p c))
    (((e.senders d.1).erase i).sort (· ≤ ·)) (T := T) fun j m T' q => ⟨_, by
      rw [testL (ne_of_mem_erase ((mem_sort _).1 m)), off_test, q.cuts], grow_seen .., fun c => by
      rw [← keyFor_comm, ← handle_tag e (x j)]; exact read_seen _ _ c _⟩
  refine ⟨T', ?_, q, fun j m => p j ((mem_sort _).2 m)⟩
  rw [tested, serve_map, h]
  exact congrArg (fun p => (pure (p, b, k, T', U) : Prog K.Z K.V _)) (by simp only [Fit, List.forall_mem_map, mem_sort, imp_and, forall_and])
/-- Both sides keep the parties, and the left side has read more. -/
def Keeps (b : Base K Γ) (k : Named Γ) (T : Sides G) (U : Own Γ) (P : β → Sides G → Prop) (r : β × Base K Γ × Left Γ) (r' : β × Base K Γ × Named Γ) : Prop :=
  r.1 = r'.1 ∧ ∃ b' T', r.2 = (b', k, T', U) ∧ r'.2 = (b', k) ∧ b'.1 = b.1 ∧ Grow T T' ∧ P r.1 T'
theorem link_toss (x) : Link (Keeps b k T U fun _ T' => T' = T) ((prim (.toss x)).serve (codeL ρ s K g) (b, k, T, U))
    ((prim (.toss x)).serve (codeR ρ s K g) (b, k)) := by
  rw [tossL, tossR, tossOf, Functor.map_map, Functor.map_map]
  exact .map ((Link.refl _).mono fun _ _ e => e ▸ ⟨rfl, _, _, rfl, rfl, rfl, .refl _, rfl⟩)
theorem link_receive (h : ∀ j ∈ (d.1.old ∪ d.1.new).erase i, ¬ Cuts T (nameOf d) i j) (c : Prop) [Decidable c] (sum) :
    Link (Keeps b k T U fun _ _ => True) ((if c then prim (.receive (nameOf d) i sum) else pure 0 : Code F Γ Dealt).serve (codeL ρ s K g) (b, k, T, U))
      ((if c then prim (.receive (nameOf d) i sum) else pure 0 : Code F Γ Dealt).serve (codeR ρ s K g) (b, k)) := by
  split_ifs
  · obtain ⟨T₂, e₂, q₂⟩ := receiveL (ρ := ρ) (s := s) (g := g) (b := b) (k := k) (T := T) (U := U) (i := i) (n := nameOf d) sum
      fun j m o => h j (erase_subset_erase i subset_union_left m) (off_back.1 o)
    rw [e₂, receiveR]
    exact .pure ⟨rfl, b, T₂, rfl, rfl, rfl, q₂, trivial⟩
  · exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, trivial⟩
theorem link_read (c : Prop) [Decidable c] (e r) : Link (Keeps b k T U fun _ T' => T' = T)
    ((if c then readToss e d r else pure (some .none) : Code F Γ _).serve (codeL ρ s K g) (b, k, T, U))
    ((if c then readToss e d r else pure (some .none) : Code F Γ _).serve (codeR ρ s K g) (b, k)) := by
  split_ifs
  exacts [link_toss (.read (nameOf d, e) (view e d) fun j => (((r.aux j).headD 0 : ℕ) : Piece)), .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, rfl⟩]
theorem hear_eq (r sum tags e) : (hear i d r sum tags (some e) : Code F Γ _) = tested i e d r.aux tags >>= fun ok => if ok then
    (if e = .four ∨ i ∈ d.1.old then readToss e d r else pure (some .none)) >>= fun v => v.elim (pure none) fun v =>
      (fun y => some (v, y)) <$> if e = .one ∧ i ∈ d.1.new then prim (.receive (nameOf d) i sum) else pure 0 else pure none := by
  rw [hear]
  refine congrArg (tested i e d r.aux tags >>= ·) (funext fun ok => ?_)
  split_ifs <;> first | rfl | exact congrArg _ (funext fun v => by cases v <;> rfl)
theorem link_hear (h : ∀ j ∈ (d.1.old ∪ d.1.new).erase i, ¬ Cuts T (nameOf d) i j) (r sum tags e) :
    Link (Keeps b k T U fun y T' => y.isSome → e = some .one → ∀ j ∈ (d.1.old ∪ d.1.new).erase i, j ∉ G.C → T'.read i (keyFor (nameOf d) i j))
      ((hear i d r sum tags e).serve (codeL ρ s K g) (b, k, T, U)) ((hear i d r sum tags e).serve (codeR ρ s K g) (b, k)) := by
  rcases e with _ | e
  · exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, fun _ c => nomatch c⟩
  obtain ⟨T₁, e₁, q₁, p₁⟩ := testedL (ρ := ρ) (s := s) (g := g) (b := b) (k := k) (T := T) (U := U) (i := i) (d := d) e r.aux tags
  have all : (∀ j ∈ (e.senders d.1).erase i, ¬ Cuts T (nameOf d) i j) = True := eq_true fun j m => h j (erase_subset_erase i (senders_sub e d.1) m)
  rw [all, true_and] at e₁
  rw [hear_eq, serve_seq, serve_seq, e₁, testedR, pure_bind, pure_bind]
  have p {T'} (q : Grow T₁ T') (c : some e = some .one) : ∀ j ∈ (d.1.old ∪ d.1.new).erase i, j ∉ G.C → T'.read i (keyFor (nameOf d) i j) := by
    cases c; exact fun j m c => q.2.2 _ _ (p₁ j m c)
  dsimp only
  by_cases ok : Fit g k i d e r.aux tags
  swap; · rw [if_neg ok]; exact .pure ⟨rfl, b, T₁, rfl, rfl, rfl, q₁, fun c => nomatch c⟩
  rw [if_pos ok, serve_seq, serve_seq]
  refine (link_read _ e r).bind ?_
  rintro ⟨_ | v, _⟩ ⟨_, _⟩ ⟨rfl, b', _, rfl, rfl, hb, -, rfl⟩
  · exact .pure ⟨rfl, b', _, rfl, rfl, hb, q₁, fun c => nomatch c⟩
  rw [Option.elim, serve_map, serve_map]
  refine .map ((link_receive (fun j m o => h j m (q₁.cuts.1 o)) _ sum).mono ?_)
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, b₂, T₂, rfl, rfl, hb₂, q₂, -⟩
  exact ⟨rfl, b₂, T₂, rfl, rfl, hb₂.trans hb, q₁.trans q₂, fun _ => p q₂⟩

/-- Fresh values at the places that `A` marks. -/
def fresh {Q Y : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (A : Party G → Prop) (l : List (Party G)) (v : List Y) : Prog Q R (List Y) :=
  (l.zip v).mapM fun y => if A y.1 then sample (unif Y) else pure y.2
theorem link_fresh {Y : Type} [Fintype Y] [Nonempty Y] {x : Party G → In G} (inj : Injective x) {φ : Party G → Γ.Tag × Dealt → Y}
    (hφ : ∀ j, (unif _).map (φ j) = unif Y) {f : Party G → Code F Γ Y} {A : Party G → Prop} {v : Party G → Y} (l : List (Party G)) (nd : l.Nodup)
    (h₁ : ∀ j ∈ l, A j → ∀ T' U', Grow T T' → (f j).serve (codeL ρ s K g) (b, k, T', U') =
      (fun r => (φ j r.1, b, k, T'.mark i (handle (x j)), r.2)) <$> lookup U' (i, x j))
    (h₂ : ∀ j ∈ l, ¬ A j → ∀ T' U', Grow T T' → ∃ T'', (f j).serve (codeL ρ s K g) (b, k, T', U') = pure (v j, b, k, T'', U') ∧ Grow T' T'')
    (hU : ∀ j ∈ l, U (i, x j) = none) :
    Link (fun r ts => r.1 = ts ∧ ∃ T' U', r.2 = (b, k, T', U') ∧ Grow T T' ∧ ∀ y, U' y ≠ none → U y ≠ none ∨ ∃ j, y = (i, x j))
      ((l.mapM f).serve (codeL ρ s K g) (b, k, T, U)) (fresh A l (l.map v)) := by
  induction l generalizing T U with
  | nil => exact .pure ⟨rfl, _, _, rfl, .refl _, fun _ => .inl⟩
  | cons j l ih =>
    have next {T₁ U₁} (q : Grow T T₁) (u : ∀ y, U₁ y ≠ none → U y ≠ none ∨ y = (i, x j)) (a : Y) : Link (fun r ts => r.1 = ts ∧ ∃ T' U',
        r.2 = (b, k, T', U') ∧ Grow T T' ∧ ∀ y, U' y ≠ none → U y ≠ none ∨ ∃ j, y = (i, x j))
        ((l.mapM f).serve (codeL ρ s K g) (b, k, T₁, U₁) >>= fun r => pure (a :: r.1, r.2)) (fresh A l (l.map v) >>= fun r => pure (a :: r)) := by
      refine (ih (T := T₁) (U := U₁) (List.nodup_cons.1 nd).2 (fun j m c T' U' q' => h₁ j (.tail _ m) c T' U' (q.trans q'))
        (fun j m c T' U' q' => h₂ j (.tail _ m) c T' U' (q.trans q')) fun j' m => by_contra fun n => (u _ n).elim (· (hU j' (.tail _ m)))
          fun e => (List.nodup_cons.1 nd).1 (inj (Prod.mk.inj e).2 ▸ m)).bind ?_
      rintro ⟨_, _⟩ _ ⟨rfl, T', U', rfl, q', u'⟩
      exact .pure ⟨rfl, T', U', rfl, q.trans q', fun y n => (u' y n).elim (fun n => (u y n).imp_right fun e => ⟨j, e⟩) .inr⟩
    simp only [fresh, List.map_cons, List.zip_cons_cons, List.mapM_cons, serve_seq, serve_pure]
    by_cases c : A j
    · rw [h₁ j (.head _) c T U (.refl _), if_pos c, lookup, hU j (.head _), Functor.map_map, bind_map_left]
      refine (link_draw (φ j) (hφ j)).bind ?_
      rintro a _ rfl
      exact next (.mark ..) (fun y n => (Classical.em (y = (i, x j))).symm.imp_left fun e q => n ((update_other _ e _).trans q)) _
    · obtain ⟨T₁, e, q⟩ := h₂ j (.head _) c T U (.refl _)
      rw [e, if_neg c, pure_bind, pure_bind]
      exact next q (fun _ => .inl) _
theorem unif_tag : (unif (Γ.Tag × Dealt)).map (·.1) = unif Γ.Tag := ext_mean fun f => by rw [mean_map, mean_unif_prod]; simp only [mean_const]
theorem unif_sealed (m : Dealt) : (unif (Γ.Tag × Dealt)).map (m + ·.2) = unif Dealt := ext_mean fun f => by
  rw [mean_map, mean_unif_prod]; exact (mean_const ..).trans (mean_unif_equiv (Equiv.addLeft m) f)
def nameIn : In G → Name G | .inl x => nameOf x.2.2.2.1 | .inr x => x.1
/-- The message with fresh tags and ciphertexts for the peers that `A` marks. -/
def remade {Q : Type} {R : Q → Type} (A : Party G → Prop) (i : Party G) (t : Task G) (m : Message Γ) : Prog Q R (Message Γ) :=
  fresh A (((t.old ∪ t.new).erase i).sort (· ≤ ·)) m.tags >>= fun ts => fresh A ((t.new.erase i).sort (· ≤ ·)) m.sealed >>= fun ys =>
    pure { m with tags := ts, sealed := ys }
theorem emit_eq (body e) (y : Party G → Dealt) : (emit i d ⟨body, some e, y⟩ : Code F Γ _) =
    (if e ≠ .final ∧ i ∈ e.pieces d.1 then ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e) i (view e d))) else pure []) >>= fun x =>
    ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM fun j => prim (.tag e i j d x)) >>= fun tags =>
    (fun z => ⟨body, x, tags, z⟩) <$> if e = .one ∧ i ∈ d.1.old then
      ((d.1.new.erase i).sort (· ≤ ·)).mapM fun j => prim (.encrypt (nameOf d) i j (y j)) else pure [] := by
  unfold emit; dsimp only; split_ifs <;> rfl
theorem link_reveal (c : Prop) [Decidable c] (e) : Link (Keeps b k T U fun _ T' => T' = T)
    ((if c then ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e) i (view e d))) else pure [] : Code F Γ _).serve (codeL ρ s K g) (b, k, T, U))
    ((if c then ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e) i (view e d))) else pure [] : Code F Γ _).serve (codeR ρ s K g) (b, k)) := by
  split_ifs
  · rw [serve_map, serve_map]
    refine .map ((link_toss (.reveal (nameOf d, e) i (view e d))).mono ?_)
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, rfl⟩
theorem link_plain (h : ∀ j ∈ (d.1.old ∪ d.1.new).erase i, ¬ Cuts T (nameOf d) i j) (m : Said G) : Link (Keeps b k T U fun _ _ => True)
    ((emit i d m).serve (codeL ρ s K g) (b, k, T, U)) ((emit i d m).serve (codeR ρ s K g) (b, k)) := by
  obtain ⟨body, _ | e, y⟩ := m
  · exact .pure ⟨rfl, b, T, rfl, rfl, rfl, .refl _, trivial⟩
  rw [emit_eq, serve_seq, serve_seq]
  refine (link_reveal _ e).bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, b', _, rfl, rfl, hb, -, rfl⟩
  obtain ⟨T₁, e₁, q₁, -⟩ := listL (host := codeL ρ s K g) (b', k, ·, U) (f := fun j => prim (.tag e i j d x)) (P := fun _ _ => True)
    (fun _ _ _ _ _ => trivial) (((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)) fun j m T₁ q =>
      ⟨_, tagL_on fun o => h j ((mem_sort _).1 m) (q.cuts.1 (off_tag.1 o)), grow_seen .., trivial⟩
  rw [serve_seq, serve_seq, e₁, listR (f := fun j => prim (.tag e i j d x)) _ fun j _ => tagR e d x, pure_bind, pure_bind, serve_map, serve_map]
  split_ifs
  swap; · exact .pure ⟨rfl, b', T₁, rfl, rfl, hb, q₁, trivial⟩
  obtain ⟨T₂, e₂, q₂, -⟩ := listL (host := codeL ρ s K g) (b', k, ·, U) (f := fun j => prim (.encrypt (nameOf d) i j (y j))) (P := fun _ _ => True)
    (fun _ _ _ _ _ => trivial) ((d.1.new.erase i).sort (· ≤ ·)) (T := T₁) fun j m T₂ q => ⟨_, encryptL_on fun o =>
      h j (erase_subset_erase i subset_union_right ((mem_sort _).1 m)) ((q₁.trans q).cuts.1 o), grow_seen .., trivial⟩
  rw [e₂, listR (f := fun j => prim (.encrypt (nameOf d) i j (y j))) _ fun j _ => encryptR (nameOf d) (y j)]
  exact .pure ⟨rfl, b', T₂, rfl, rfl, hb, q₁.trans q₂, trivial⟩
theorem link_emit {A : Party G → Prop} (hA : ∀ j ∈ (d.1.old ∪ d.1.new).erase i, A j ↔ Cuts T (nameOf d) i j)
    (hU : ∀ x, nameIn x = nameOf d → U (i, x) = none) (m : Said G) :
    Link (fun r r' => r.1 = r'.1 ∧ ∃ b' T' U', r.2 = (b', k, T', U') ∧ r'.2 = (b', k) ∧ b'.1 = b.1 ∧ Grow T T' ∧
      ∀ y, U' y ≠ none → U y ≠ none ∨ y.1 = i ∧ nameIn y.2 = nameOf d) ((emit i d m).serve (codeL ρ s K g) (b, k, T, U))
      ((emit i d m).serve (codeR ρ s K g) (b, k) >>= fun r => (·, r.2) <$> remade A i d.1 r.1) := by
  obtain ⟨body, _ | e, y⟩ := m
  · simp only [emit, serve_pure, pure_bind, remade, fresh, List.zip_nil_right, List.mapM_nil, map_pure]
    exact .pure ⟨rfl, b, T, U, rfl, rfl, rfl, .refl _, fun _ => .inl⟩
  rw [emit_eq, serve_seq, serve_seq, LawfulMonad.bind_assoc]
  refine (link_reveal _ e).bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, b', T, rfl, rfl, hb, -, rfl⟩
  have name (j) : nameIn (tagIn e i j d x) = nameOf d := nameOf_between ..
  have tags := link_fresh (ρ := ρ) (s := s) (g := g) (b := b') (k := k) (T := T) (U := U) (i := i) (x := fun j => tagIn e i j d x)
    (fun _ _ q => by cases q; rfl) (fun _ => unif_tag) (f := fun j => prim (.tag e i j d x)) (A := A) _ (sort_nodup ((d.1.old ∪ d.1.new).erase i) (· ≤ ·))
    (fun j m c T₁ U₁ q => tagL_off (off_tag.2 (q.cuts.2 ((hA j ((mem_sort _).1 m)).1 c))))
    (fun j m c T₁ U₁ q => ⟨_, tagL_on fun o => c ((hA j ((mem_sort _).1 m)).2 (q.cuts.1 (off_tag.1 o))), grow_seen ..⟩) fun j _ => hU _ (name j)
  rw [serve_seq, serve_seq, listR (f := fun j => prim (.tag e i j d x)) _ fun j _ => tagR e d x, pure_bind, serve_map]
  by_cases c : e = .one ∧ i ∈ d.1.old
  · rw [if_pos c, listR (f := fun j => prim (.encrypt (nameOf d) i j (y j))) _ fun j _ => encryptR (nameOf d) (y j), map_pure, pure_bind, remade, _root_.map_bind]
    refine tags.bind ?_
    rintro ⟨_, _⟩ ts ⟨rfl, T₁, U₁, rfl, q₁, u₁⟩
    have sub {j} (m : j ∈ (d.1.new.erase i).sort (· ≤ ·)) := hA j (erase_subset_erase i subset_union_right ((mem_sort _).1 m))
    rw [serve_map, _root_.map_bind]
    refine (link_fresh (x := fun j => .inr (nameOf d, i, j)) (fun _ _ q => by cases q; rfl) (fun j => unif_sealed (y j)) _ (sort_nodup ..)
      (fun j m c T₂ U₂ q => encryptL_off ((q₁.trans q).cuts.2 ((sub m).1 c)))
      (fun j m c T₂ U₂ q => ⟨_, encryptL_on fun o => c ((sub m).2 ((q₁.trans q).cuts.1 o)), grow_seen ..⟩)
      fun j _ => by_contra fun n => (u₁ _ n).elim (· (hU _ rfl)) fun ⟨_, q⟩ => nomatch q).bind ?_
    rintro ⟨_, _⟩ ys ⟨rfl, T₂, U₂, rfl, q₂, u₂⟩
    refine .pure ⟨rfl, b', T₂, U₂, rfl, rfl, hb, q₁.trans q₂, fun z n => (u₂ z n).elim (fun n => (u₁ z n).imp_right ?_) fun ⟨_, q⟩ => .inr (q ▸ ⟨rfl, rfl⟩)⟩
    rintro ⟨j, rfl⟩; exact ⟨rfl, name j⟩
  · rw [if_neg c, serve_pure, map_pure, pure_bind, remade, _root_.map_bind]
    refine tags.bind ?_
    rintro ⟨_, _⟩ ts ⟨rfl, T₁, U₁, rfl, q₁, u₁⟩
    simp only [fresh, List.zip_nil_right, List.mapM_nil, pure_bind, map_pure, serve_pure]
    refine .pure ⟨rfl, b', T₁, U₁, rfl, rfl, hb, q₁, fun z n => (u₁ z n).imp_right ?_⟩
    rintro ⟨j, rfl⟩; exact ⟨rfl, name j⟩
end MoulinBlock.EngineWire.Apart
