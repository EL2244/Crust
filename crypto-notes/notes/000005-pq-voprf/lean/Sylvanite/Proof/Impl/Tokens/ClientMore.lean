import Sylvanite.Proof.Impl.Tokens.ClientLocal
/-! The statements of Spec/Tokens/Client.lean on the URL and the wallet. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client
variable {c : accept.Config} {o : Runs.Run} {o' : MObj}
set_option linter.unusedSectionVars false

theorem Rel.swapW (h : Rel c o o') {old new} (ha : o.act = .Swap 2#u8 old new) :
    ∃ x, o'.act = .swapW (vV old) x ∧ vV new = x.bytes := by
  have := ha ▸ h.act
  cases q : o'.act <;> rw [q] at this <;> try (exfalso; cases this; done)
  · obtain ⟨r, -⟩ := BAction.swap.inj this
    exact absurd (q.trans (by rw [← r]; rfl)) ((act_shape h.reach).2 _ _)
  · obtain ⟨-, rfl, e⟩ := BAction.swap.inj this; exact ⟨_, rfl, e⟩

theorem rust_postUrl : Runs.PostUrl := by
  intro c o u f b l hr ha
  obtain ⟨o', h⟩ := reach_rel hr
  obtain ⟨hi, p, e', ns, hp⟩ := h.reach.at (of_post (ha ▸ h.act :))
  rw [hp] at hi
  obtain ⟨⟨_, _, e⟩, ⟨⟨-, -, d', hu, -, url, -⟩, -⟩, -⟩ := hi
  obtain ⟨d, rfl, q⟩ := h.uses hu
  obtain ⟨r, e1, q1⟩ := ok_of (request_url_spec c h.ok d.listed.uri.deref)
  rw [deref_val'] at q1
  replace q1 := q1.trans url
  rcases r with x | _
  · exact ⟨d, q, vec_inj ((Except.ok.inj q1).trans (Action.post.inj e).1.symm) ▸ e1⟩
  · cases q1

theorem Rel.wallet (h : Rel c o o') {old w'} (m : (.readW, .wallet old (some w')) ∈ o'.cur) : ∃ y w, vV y = old ∧
    walletV w = w' ∧ (.Read 2#u8, .Bytes y) ∈ o.cur ∧ record.read_wallet y.deref = .ok (some w) ∧
    w.held.length ≤ 1024 ∧ ∀ x ∈ w.held.val.map credV, x.ext.length ≤ 256 := by
  obtain ⟨a, ev, n1, qa, qe⟩ := h.pair m
  obtain ⟨r, rfl, hr⟩ := inv_read qa
  obtain ⟨y, rfl, rfl, dec⟩ := inv_wallet qe
  obtain rfl : r = 2#u8 := byte_eq hr
  obtain ⟨w, e1, q1⟩ := ok_of (c_read_wallet y.deref)
  rw [deref_val', ← vV_eq] at q1
  obtain ⟨w, rfl, rfl⟩ := Option.map_eq_some_iff.1 (q1.trans dec)
  exact ⟨y, w, rfl, rfl, n1, e1, dec_ok dec.symm⟩

open Classical in
theorem rust_walletOk : Runs.WalletOk := by
  intro c o old new hr ha op
  obtain ⟨o', h⟩ := reach_rel hr
  · obtain ⟨x, a', hx⟩ := h.swapW ha
    obtain ⟨p, got, pp⟩ := (h.reach.swapW a').resolve_left fun q => by
      obtain ⟨z, m, u⟩ := (silent _ _ _ _ _ _ h.reach).2 (by rw [h.op, op]; rfl) (by rw [a']; rfl)
      exact (q.1 z m).1 u
    have g := h.more
    have i := h.inv
    rw [pp] at i
    rw [pp, a'] at g
    obtain ⟨⟨e', ns, hk, -, -, a4, a5, rfl⟩, _, w', m, hv, e⟩ := g
    obtain ⟨rfl, rfl⟩ := Action.swapW.inj e
    obtain ⟨y, w, q, rfl, n1, e1, ok⟩ := h.wallet m
    obtain rfl := vec_inj q
    obtain ⟨d, e, rfl, cur, ch⟩ := h.keyOk hk
    obtain ⟨l1, -, l3, l4⟩ := h.lists
    have hz : p.till = Runs.till c o := let ⟨_, _, _, _, q, _⟩ := hk.1; q.1.trans h.till
    have dr := h.drawn a5
    have dg : p.digest.length = 32 := by
      obtain ⟨_, _, -, -, q⟩ := ch; exact (congrArg List.length q).trans (length_sha256 _)
    obtain ⟨r, e3, q3⟩ := ok_of (c_read_wallet new.deref)
    rw [deref_val', ← vV_eq, hx, decWallet, Wallet.bytes, Rec.readWallet_enc ⟨by simp only [top] at hv ⊢; omega, ?_, ?_⟩] at q3
    · obtain ⟨v, rfl, q4⟩ := Option.map_eq_some_iff.1 q3
      refine ⟨w, v, d, _, p.digest, p.ext, cur, fun x hx => ?_, n1, e1, e3, ch, congrArg Wallet.version q4, ?_⟩
      · rw [l1, a4, List.map_map] at hx
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
        exact input_of (dr n hn)
      have f : ∀ l : List record.Held, l.map Runs.parts = (l.map credV).map fun x => (x.inp.bytes, x.auth, x.ext, x.ends) :=
        fun l => by rw [List.map_map]; rfl
      have ot : others (cfgV c).kind.value p (walletV w).held = (w.held.val.filter fun y => decide (Runs.Live c o.now y ∧
          ¬ (Runs.till c o ≤ y.ends.val ∧ bytesV y.token.digest.val = p.digest ∧ Runs.str y.extensions = p.ext))).map credV := by
        rw [others, walletV, List.filter_map]
        exact congrArg _ (List.filter_congr fun y _ => decide_eq_decide.2 (and_congr (h.live hk.1.2.1 y)
          (by rw [not_and_or, not_le, ← hz]; rfl)))
      rw [f, f, show v.held.val.map credV = _ from congrArg Wallet.held q4, l1, l3, a4, ot, ← hz]
      simp only [add, List.map_map, List.map_append, List.map_drop, signed, List.map_zipWith,
        List.zipWith_map_left, List.length_map, List.length_append, List.length_zipWith]
      rfl
    · have z : ∀ l m : List (Cred Bytes Bytes), ((add l m).map Cred.row).length ≤ 1024 := fun l m => by
        rw [add, List.length_map, List.length_drop, maxHeld]; omega
      dsimp only; exact z _ _
    · intro t ht
      dsimp only at ht
      obtain ⟨t, hm, rfl⟩ := List.mem_map.1 ht
      rcases List.mem_append.1 (List.mem_of_mem_drop hm) with q | q
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_filter.1 q).1
        exact row_ok g (ok.2 _ (List.mem_map_of_mem hg))
      · have x := i.2 t q
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem q
        simp only [signed, List.getElem_zipWith] at x ⊢
        exact ⟨⟨(kinds_bounds _ h.ok.kind).1, dr _ (List.getElem_mem _), dg, length_sha256 _, l4 _ (List.getElem_mem _)⟩,
          x, hz.trans_lt (lt_of_le_of_lt (min_le_right ..) (by decide))⟩

end Sylvanite.Impl.Tok.Cl
