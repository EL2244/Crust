import MoulinUnaided.Proof.Whole.Committees.KeyEarlyInv
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {H : Bytes → Out} {K : Kem} {f : Prf G T}
  {sk : Host N → Bytes} {tab : Slot N → Bytes} {text seals : Bool} {u : Notes N T} {z : B.sight.St}
  {v : Vault N T} {F F' : Table N T}

def Grew (w w' : Ground B N) : Prop := More w.2.1 w.2.2 w'.2.1 w'.2.2
theorem Grew.refl (w : Ground B N) : Grew w w := More.refl _ _
theorem Grew.trans (w w' w'' : Ground B N) (h : Grew w w') (h' : Grew w' w'') : Grew w w'' := More.trans h h'
theorem Inv.seal (h : Inv g text u z v F) {k r i j y} (hr : Reads f k (.encryption r i j) y F F') (hi : (u.rings (.inl r, i)).isSome) :
    Inv g text u z v F' := by
  refine h.more (hr.more v) h.calm (fun _ _ he => .inl he) (fun k r' i' j' hs => ?_) (fun k r' hs => ?_)
    fun k n d hs => ?_
  · obtain hs | ⟨_, -, e⟩ := hr.new hs
    · exact h.seals _ _ _ _ hs
    · cases e; exact hi
  · exact h.pads k r' (hs.imp (fun hs => (hr.new hs).elim id fun ⟨_, _, e⟩ => nomatch e)
      fun hs => (hr.new hs).elim id fun ⟨_, _, e⟩ => nomatch e)
  · exact h.waves k n d ((hr.new hs).elim id fun ⟨_, _, e⟩ => nomatch e)
theorem on_tags (P : Finset (Party G)) (key : Party G → ℕ) (e : Party G → Heard G T) {w : Ground B N} (h : Inv g text u z w.2.1 w.2.2) :
    OnGround H K f sk tab seals (family fun i => if i ∈ P then svc (.eval (key i) (.echo (e i))) else pure 0) w
      fun tags w' => w'.1 = w.1 ∧ Inv g text u z w.2.1 w'.2.2 ∧
        (∃ s, w'.2.1 = { w.2.1 with sent := s ++ w.2.1.sent } ∧ ∀ p ∈ s, ∃ i, p.2 = e i ∧ w.2.1.key (key i) = .inr p.1) ∧
        ∀ i ∈ P, ∀ k, w.2.1.key (key i) = .inr k → (k, e i) ∈ w'.2.1.sent ∧ w'.2.2 (.named k (.echo (e i))) = some (tags i) := by
  refine (Ends'.family (I := fun w' => w'.1 = w.1 ∧ Inv g text u z w.2.1 w'.2.2 ∧
      ∃ s, w'.2.1 = { w.2.1 with sent := s ++ w.2.1.sent } ∧ ∀ p ∈ s, ∃ i, p.2 = e i ∧ w.2.1.key (key i) = .inr p.1)
    (P := fun i (t : Block) w' => i ∈ P → ∀ k, w.2.1.key (key i) = .inr k →
      (k, e i) ∈ w'.2.1.sent ∧ w'.2.2 (.named k (.echo (e i))) = some t) Grew.refl Grew.trans
    (fun i t s s' hp hr hi k hk => ⟨hr.sent (hp hi k hk).1, hr.table _ _ (hp hi k hk).2⟩) (fun i s hs => ?_)
    ⟨rfl, h, [], rfl, nofun⟩).mono fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2⟩
  refine .ite (fun _ => (on_svc _ s).mono fun r s' hd => ?_) fun hi => .pure ⟨hs, .refl _, fun h => (hi h).elim⟩
  obtain ⟨h1, h2, l, h3, h4⟩ := hs
  have hk : s.2.1.key (key i) = w.2.1.key (key i) := by rw [h3]; rfl
  obtain ⟨hz, hr, hv⟩ := hd
  refine ⟨⟨hz.trans h1, h2.reads hr id, ?_⟩, Did.more (tab := tab) (y := .eval _ _) ⟨hr, hv⟩, fun _ k e' => ?_⟩
  · rw [hk] at hv
    cases e' : w.2.1.key (key i) with
    | inl b => rw [e'] at hv; exact ⟨l, hv.trans h3, h4⟩
    | inr k =>
      rw [e', h3] at hv
      exact ⟨(k, e i) :: l, hv, List.forall_mem_cons.2 ⟨⟨i, rfl, e'⟩, h4⟩⟩
  · rw [hk, e'] at hv hr
    exact ⟨by rw [hv]; exact List.mem_cons_self .., hr.holds⟩
theorem on_seals (p : Party G → Prop) {_ : DecidablePred p} (key : Party G → ℕ) (d : T.D) {rid j} (hj : (u.rings (.inl rid, j)).isSome) {w : Ground B N}
    (h : Inv g text u z v w.2.2) : OnGround H K f sk tab seals (family fun i => if p i then
      if text = true then do
        let m ← Coin.call (Low.sealed d j i); let y : Dealt ← svc (.eval (key i) (.encryption rid j i)); pure (m + y)
      else do let m ← pure 0; let y : Dealt ← svc (.eval (key i) (.encryption rid j i)); pure (m + y)
      else pure 0) w fun _ w' => w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ Inv g text u z v w'.2.2 ∧ Grew w w' ∧
        ∀ i, p i → ∀ k, w.2.1.key (key i) = .inr k → (w'.2.2 (.named k (.encryption rid j i))).isSome := by
  refine (Ends'.family (I := fun w' => w'.1 = w.1 ∧ w'.2.1 = w.2.1 ∧ Inv g text u z v w'.2.2)
    (P := fun i _ w' => p i → ∀ k, w.2.1.key (key i) = .inr k → (w'.2.2 (.named k (.encryption rid j i))).isSome) Grew.refl Grew.trans
    (fun i t s s' hp hr hi k hk => More.isSome hr (hp hi k hk)) (fun i s hs => ?_) ⟨rfl, rfl, h⟩).mono
    fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  have read (m : Dealt) : OnGround H K f sk tab seals (do
      let y : Dealt ← svc (.eval (key i) (.encryption rid j i)); pure (m + y)) s fun _ s' =>
      (s'.1 = w.1 ∧ s'.2.1 = w.2.1 ∧ Inv g text u z v s'.2.2) ∧ Grew s s' ∧
        (p i → ∀ k, w.2.1.key (key i) = .inr k → (s'.2.2 (.named k (.encryption rid j i))).isSome) := by
    refine (on_svc _ s).bind' fun r s' hd => .pure ⟨⟨hd.1.trans hs.1, hd.2.2.trans hs.2.1, hs.2.2.seal hd.2.1 hj⟩, hd.2.more,
      fun _ k hk => ?_⟩
    have hr := hd.2.1
    rw [hs.2.1, hk] at hr
    rw [hr.holds]; rfl
  refine .ite (fun _ => .ite (fun _ => (on_sealed _ _ _ s).bind' fun m s' hm => ?_) fun _ => read 0)
    fun hi => .pure ⟨hs, .refl _, fun h => (hi h).elim⟩
  rw [hm.1]; exact read m
theorem keepsEcho : KeepsEcho := by
  intro G T N I₀ Q₀ R₀ B _ g H K nb f sk pk tab hL text seals x a e u w r n d y rid h hI hroot hlog hmet
  have hr : u.rid a.run = some rid := h.rid ▸ hI.2
  change OnGround H K f sk tab seals _ w fun (o : _ × Notes N T) w' => Safe g text o.2 w'
  unfold adds
  rw [hr]
  dsimp only
  refine Ends'.bind' (on_tags _ (u.key (.inl rid) a.seat) (fun i => ⟨n, a.seat, i, d, y⟩) h) ?_
  rintro tags w2 ⟨z2, h2, ⟨s, v2, hs⟩, -⟩
  have hring := (h.ring rid a.seat).2 ⟨_, _, hI⟩
  refine Ends'.bind' (on_seals (fun i => n = .inl .one ∧ a.seat ∈ a.task.old ∧ i ∈ (a.task.new \ G.C).erase a.seat)
    (u.key (.inl rid) a.seat) d hring h2) ?_
  rintro sv w4 ⟨z4, v4, h4, -, hseal⟩
  refine Ends'.pure (Or.inr ?_)
  dsimp only
  rw [v2] at v4
  have hm : More w.2.1 w4.2.2 w4.2.1 w4.2.2 := by
    rw [v4]; exact ⟨List.prefix_rfl, List.subset_append_right _ _, fun _ _ h => h, rfl⟩
  rw [z4, z2]
  refine h4.more hm (by rw [v4]; exact h.calm) (fun k e he => ?_) h4.seals h4.pads h4.waves
  rw [v4] at he
  refine (List.mem_append.1 he).symm.imp id fun he => ?_
  obtain ⟨i, rfl, hk⟩ := hs _ he
  exact ⟨_, _, _, hI, hroot, hm.key hk, hlog, hmet, fun h1 h2 h3 => by rw [v2] at hseal; exact hseal i ⟨h1, h2, h3⟩ k hk⟩
end MoulinUnaided.Whole.Pairwise.OnHosts
