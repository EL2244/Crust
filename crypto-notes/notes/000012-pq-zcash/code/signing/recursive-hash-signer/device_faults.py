# Fault runs against the signer's firmware on the Cortex-M4 emulator. PROCS in the environment sets the number of
# processes.
import os, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '../../shared/hash-tree-device')
import campaign

campaign.campaign(192)
