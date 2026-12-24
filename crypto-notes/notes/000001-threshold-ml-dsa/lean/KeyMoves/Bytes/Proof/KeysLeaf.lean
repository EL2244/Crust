import KeyMoves.Bytes.Proof.KeysAsk

/-! # Bytes and symbols: leaves as they are sent, and disputes -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {S : Term T → Prop} {u : Store F} {b : Book F} {p n j : ℕ} {v v' : Invite (On T)} {nc nc' : Nonce} {a : Leaf (On T)}
  {h t : KeyMoves.Key (On T)} {K own' : Com (On T)}
/-- The leaf that goes out for the half `h` and the tag key `t`. -/
def sentOf (X : Case F) (v : Invite (On T)) (nc' : Nonce) (a : Leaf (On T)) (h t : KeyMoves.Key (On T)) : Leaf (On T) :=
  { a with ek := (((v.side a.dst.new).line a.dst.index).getD (0, 0)).1, half := .own (X.str (.half false h nc' a.src a.dst))
           tagKey := .own (X.str (.half true t nc' a.src a.dst)) }
theorem stays_half {β i j} (e : b.Has (.half β h nc i j)) : X.Stays b (·.half X.G β nc i j (.own (X.str (.half β h nc i j)))) h :=
  fun _ le g => by simp only [Book.half, Book.via, g.find_of (e.up le) rfl, Option.bind_some, if_true, Option.getD_some]
theorem sentLeaf_gives [Easy S] (hn : X.Stays u.book (·.nonce X.G nc) nc') (hh : X.Key u.book a.half h) (ht : X.Key u.book a.tagKey t) :
    X.Gives S u (sentLeaf v nc a) (X.sentOf v nc' a h t) fun b => b.Has (.half false h nc' a.src a.dst) ∧ b.Has (.half true t nc' a.src a.dst) :=
  (half_gives hh hn).bind fun _ n q => (half_gives (ht.up n.le) (hn.up n.le)).bind fun _ n' q' => .pure ⟨q.up n'.le, q'⟩
theorem stays_sent {c'} (q : b.Has (.half false h nc' a.src a.dst) ∧ b.Has (.half true t nc' a.src a.dst)) (hc : X.Stays b (·.ct X.G a.ct) c') :
    X.Stays b (·.leaf X.G K nc' (X.sentOf v nc' a h t)) ⟨a.src, a.dst, X.G.ekIn K (((v.side a.dst.new).line a.dst.index).getD (0, 0)).1, c', h, t⟩ :=
  fun c le g => by simp only [Book.leaf, sentOf, hc c le g, stays_half q.1 c le g, stays_half q.2 c le g]
/-- An own leaf, as it was sent. -/
theorem stays_own_sent {a'} (o : X.Stays b (·.own X.G a) a') (f : X.Fine b) (side : v'.side a'.dst.new = X.G.com (v.side a'.dst.new))
    (tgt : ∃ x ∈ (v'.side a'.dst.new).line a'.dst.index, a'.ct.target = x.1)
    (q : b.Has (.half false a'.half nc' a.src a.dst) ∧ b.Has (.half true a'.tagKey nc' a.src a.dst)) :
    X.Stays b (·.leaf X.G (v.side a.dst.new) nc' (X.sentOf v nc' a a'.half a'.tagKey)) a' := by
  have := stays_sent (K := v.side a.dst.new) (v := v) q (own_parts o).1
  obtain rfl : b.own X.G a = a' := o b le_rfl f
  obtain ⟨x, hx, e⟩ := tgt
  rw [side, X.G.com_line] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  rwa [show (v.side a.dst.new).line a.dst.index = some y from hy, show X.G.ekIn (v.side a.dst.new) ((some y).getD (0, 0)).1 = (b.ct X.G a.ct).target from e.symm] at this
theorem leaf_word {x x'} (hv : X.Stays b (·.invite X.G v) v') (hn : X.Stays b (·.nonce X.G nc) nc') (hx : X.Stays b (·.leaf X.G (v.side x.dst.new) nc' x) x') :
    X.Word b (.leaf v nc x) (.leaf v' nc' x') ∧ X.Word b (.dispute v nc x) (.dispute v' nc' x') :=
  ⟨fun c le g => by simp only [Book.word, hv c le g, hn c le g, hx c le g], fun c le g => by simp only [Book.word, hv c le g, hn c le g, hx c le g]⟩
theorem coins_any (hp : p < F.n) (h : u.book.Has (.cap (.kept p (X.G.com K) j n))) : let k := KeyMoves.Key.kept p (X.G.com K) j n
    X.Gives S u (coins X.G.P p own' K j n) (if X.G.IsSlot k then none else some (X.raw (.cap k)).coins) fun _ => True := .intro fun w _ => by
  by_cases hn : n < F.cap
  · exact coins_gives hp hn h
  have no : ¬ X.G.IsSlot (.kept p (X.G.com K) j n) := fun yes => by
    rcases w.terms _ h with ⟨p₁, K₁, j₁, n₁, c, d⟩ | ⟨y, -, K₁, j₁, c, -⟩
    · obtain ⟨a, d⟩ := Option.isSome_iff_exists.1 d
      exact (w.coins _ _ _ _ a d).2.2 (c ▸ yes)
    · exact hn ((KeyMoves.Key.kept.inj c).2.2.2 ▸ y.2.1.2)
  simp only [coins, slot, hn, and_false, dif_neg, not_false_eq_true, if_neg no]
  exact ((coins_call no (.inl h)).map _).mono fun _ _ _ => trivial
/-- The leaf of a run toward `l`, as the place forms it again. -/
theorem out_parts {r r' : KeyMoves.Run (On T)} {l a'} (rel : X.Run b p r r') (f : X.Fine b) (fine : r'.Fine X.G.D p n) (ea : r.out l = some a)
    (ea' : r'.out l = some a') : X.Key b a.half a'.half ∧ X.Key b a.tagKey a'.tagKey ∧ b.Has (.cap a'.ct.secret) ∧ ∀ b', b ≤ b' → X.Fine b' → b'.Has (.nonce p n) →
      b'.Has (.half false a'.half (p, n) a.src a.dst) ∧ b'.Has (.half true a'.tagKey (p, n) a.src a.dst) →
      X.Word b' (.dispute r.invite (0, X.str (.nonce p n)) (X.sentOf r.invite (p, n) a a'.half a'.tagKey)) (.dispute r'.invite (p, n) a') := by
  have F := rel.fields f
  have o := F.out l
  rw [ea, ea'] at o
  cases o with | some o =>
  obtain ⟨-, dst, -, tgt, ⟨m, sec⟩, -⟩ := fine.out l a' ea'
  exact ⟨(own_parts o).2.1, (own_parts o).2.2, (has_cap (own_parts o).1 f sec).1, fun b' le g q q' =>
    (leaf_word (F.invite.up le) (stays_nonce q g.toFit) (stays_own_sent (o.up le) g (F.side _) (dst ▸ tgt) q')).2⟩
end Case

end KeyMoves.Bytes
