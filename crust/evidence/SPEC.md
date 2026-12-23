# Vault withdrawal queue: the rules

One vault and one receipt. Ops 5 (request), 6 (cancel) and 9 (settle). Each rule is a theorem of the same name in
`VaultQueue.lean`, and `python3 crust/evidence_check.py` puts each one to the Lean kernel.

- **R-1 `settle_never_pays_more_than_the_request_cap`**: a settle pays at most the cap fixed when the withdrawal was requested.
- **R-2 `settle_never_pays_more_than_pro_rata`**: a settle pays at most the queued shares' fraction of the vault's value.
- **R-3 `settle_burns_exactly_the_queue`**: the vault's shares, its pending shares and the receipt's shares each drop by exactly the queued amount.
- **R-4 `a_settled_queue_cannot_settle_again`**: a second settle of the same queue is refused, whatever the NAV and slot.
- **R-5 `settle_never_lowers_the_value_of_remaining_shares`**: value per share for everyone still in the vault does not go down.
- **R-6 `settle_leaves_the_dead_shares`**: at least 1,000 shares stay in the vault.
- **R-7 `a_request_waits_out_its_delay`**: a request cannot settle before its slot plus the vault's delay.
- **R-8 `cancel_gives_back_what_request_queued`**: cancelling a request restores the vault's and the receipt's share counts.
- **R-9 `the_queue_stays_backed_through_any_history`**: after any sequence of requests, cancels and settles, the queue is still covered by the receipt's shares and the vault's counters.

To add a rule, write one more line here and a theorem of the same name. A rule without a proof is reported as a failure.
